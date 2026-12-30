import LJExp.Vibration.Point
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Spreading a point over a diagonal on the two-dimensional torus

At layer `r`, split the mass at position `j` in proportions `j+1` and
`r+1-j`. This sends the uniform law to the uniform law on the next layer.
The squared flow costs a harmonic sum, and no edge occurs twice.
-/

open Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M]

def H (M : ℕ) := 1 + Real.log M

lemma H_one (M : ℕ) [NeZero M] : 1 ≤ H M :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast NeZero.one_le))

def pt (i : Tor M) (r j : ℕ) : Tor M := i + ((j : ZMod M), (r : ZMod M) - j)

def layer (u : Tor M → Plane) (i : Tor M) (r : ℕ) : Plane :=
  ((r : ℝ) + 1)⁻¹ • ∑ j ∈ range (r+1), u (pt i r j)

def localSq (u : Tor M → Plane) (p : Tor M) :=
  ‖diff u (1,0) p‖ ^ 2 + ‖diff u (0,1) p‖ ^ 2

omit [NeZero M] in
lemma localSq_nonneg (u : Tor M → Plane) (p : Tor M) : 0 ≤ localSq u p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma layers_energy (u : Tor M → Plane) (i : Tor M) :
    ∑ r ∈ range M, ∑ j ∈ range M, localSq u (pt i r j) = gradSq u := by
  let f := fun a : Fin M × Fin M => pt i a.1.val a.2.val
  have inj : Function.Injective f := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    have he := add_left_cancel (show pt i r j = pt i s k from h)
    have h₁ : (j.val : ZMod M) = k.val := congrArg Prod.fst he
    have h₂ : (r.val : ZMod M) - j.val = (s.val : ZMod M) - k.val := congrArg Prod.snd he
    rw [h₁] at h₂
    have h₃ (a b : Fin M) (h : (a.val : ZMod M) = b.val) : a = b := by
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
        congrArg ZMod.val h
    exact Prod.ext (h₃ _ _ (sub_left_inj.mp h₂)) (h₃ _ _ h₁)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Tor, ZMod.card]⟩)
  have he := Equiv.sum_comp e (localSq u)
  change (∑ p, localSq u (f p)) = _ at he
  rw [Fintype.sum_prod_type] at he
  change (∑ r : Fin M, ∑ j : Fin M, localSq u (pt i r.val j.val)) = _ at he
  have hx (r : ℕ) := Fin.sum_univ_eq_sum_range (fun j => localSq u (pt i r j)) M
  simp only [hx] at he
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ range M, localSq u (pt i r j))] at he
  rw [he]
  exact sum_add_distrib

private lemma split_sum (v : ℕ → Plane) (r : ℕ) :
    ∑ j ∈ range (r+1), (((j : ℝ)+1) • v (j+1) + ((r : ℝ)+1-j) • v j) =
      ((r : ℝ)+1) • ∑ j ∈ range (r+2), v j := by
  have h₁ := sum_range_succ' (fun j => (j : ℝ) • v j) (r+1)
  have h₂ := sum_range_succ (fun j => ((r : ℝ)+1-j) • v j) (r+1)
  simp only [Nat.cast_zero, Nat.cast_succ, zero_smul,
    sub_self, add_zero] at h₁ h₂
  rw [sum_add_distrib, ← h₁, ← h₂, ← sum_add_distrib, smul_sum]
  exact sum_congr rfl fun j _ => by rw [← add_smul, add_sub_cancel]

private def flow (u : Tor M → Plane) (i : Tor M) (r j : ℕ) :=
  ((j : ℝ)+1) • diff u (1,0) (pt i r j) +
    ((r : ℝ)+1-j) • diff u (0,1) (pt i r j)

omit [NeZero M] in
private lemma flow_sum (u : Tor M → Plane) (i : Tor M) (r : ℕ) :
    ∑ j ∈ range (r+1), flow u i r j =
      (((r : ℝ)+1) * (r+2)) • (layer u i (r+1) - layer u i r) := by
  have h (j : ℕ) : flow u i r j =
      (((j : ℝ)+1) • u (pt i (r+1) (j+1)) + ((r : ℝ)+1-j) • u (pt i (r+1) j)) -
        ((r : ℝ)+2) • u (pt i r j) := by
    have h₁ : pt i r j + offset M (1,0) = pt i (r+1) (j+1) := by
      ext <;> simp [pt, offset]
      abel
    have h₂ : pt i r j + offset M (0,1) = pt i (r+1) j := by
      ext <;> simp [pt, offset]
      abel
    rw [flow, diff, diff, h₁, h₂]; module
  simp only [h, sum_sub_distrib, ← smul_sum]
  rw [split_sum (fun j => u (pt i (r+1) j)), layer, layer, Nat.cast_succ,
    show (r : ℝ)+1+1 = r+2 by ring, smul_sub, smul_smul, smul_smul,
    mul_inv_cancel_right₀ (by positivity), mul_comm ((r : ℝ)+1),
    mul_inv_cancel_right₀ (by positivity)]

omit [NeZero M] in
private lemma flow_bound (u : Tor M → Plane) (i : Tor M) (r : ℕ) :
    ((r : ℝ)+1) * ‖layer u i (r+1) - layer u i r‖ ^ 2 ≤
      2 * ∑ j ∈ range (r+1), localSq u (pt i r j) := by
  let a := (r : ℝ)+2
  have ha : 0 < a := by unfold a; positivity
  have h (j : ℕ) (hj : j ∈ range (r+1)) :
      ‖flow u i r j‖ ^ 2 ≤ (2 * a ^ 2) * localSq u (pt i r j) := by
    have hj' : (j : ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have hb : 0 ≤ (r : ℝ)+1-j := by linarith
    refine (norm_sq_sum_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hb, mul_pow, mul_pow, localSq, mul_assoc, mul_add (a^2)]
    have h₁ : (j : ℝ)+1 ≤ a := by unfold a; linarith
    have h₂ : (r : ℝ)+1-j ≤ a := by unfold a; linarith
    gcongr
  have h₁ := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range (r+1)) (flow u i r)) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)))
  rw [flow_sum, norm_smul, Real.norm_of_nonneg (by positivity), card_range,
    Nat.cast_succ, ← mul_sum] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < ((r : ℝ)+1) * a ^ 2 by positivity)
  unfold a at *
  linarith only [h₁]

/-- A point spread over any diagonal segment of length at most the period. -/
theorem spread_to (u : Tor M → Plane) (i : Tor M) {N : ℕ} [NeZero N] (hN : N ≤ M) :
    ‖layer u i (N-1) - u i‖ ^ 2 ≤ H N * (2 * gradSq u) := by
  let v := fun r => layer u i (r+1) - layer u i r
  have hz : layer u i 0 = u i := by simp [layer, pt, show ((0,0) : Tor M) = 0 from rfl]
  rw [← hz, ← sum_range_sub (layer u i)]
  have h (j : ℕ) : √(((j:ℝ)+1)⁻¹) * √(((j:ℝ)+1) * ‖v j‖ ^ 2) = ‖v j‖ := by
    rw [← Real.sqrt_mul (by positivity), inv_mul_cancel_left₀ (by positivity),
      Real.sqrt_sq (norm_nonneg _)]
  have h₁ := sum_mul_sq_le_sq_mul_sq (range (N-1))
    (fun j => √(((j:ℝ)+1)⁻¹)) (fun j => √(((j:ℝ)+1) * ‖v j‖ ^ 2))
  have e₁ (j : ℕ) : √(((j:ℝ)+1)⁻¹) ^ 2 = ((j:ℝ)+1)⁻¹ := Real.sq_sqrt (by positivity)
  have e₂ (j : ℕ) : √(((j:ℝ)+1) * ‖v j‖ ^ 2) ^ 2 = ((j:ℝ)+1) * ‖v j‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [h, e₁, e₂] at h₁
  have h₂ : ∑ j ∈ range (N-1), ((j : ℝ)+1)⁻¹ ≤ H N := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N 1))
      (fun _ _ _ => by positivity)).trans ?_
    simpa [harmonic, H] using harmonic_le_one_add_log N
  have h₃ : ∑ j ∈ range (N-1), ((j : ℝ)+1) * ‖v j‖ ^ 2 ≤ 2 * gradSq u := by
    rw [← layers_energy u i, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono ((Nat.sub_le N 1).trans hN))
      (fun _ _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => localSq_nonneg _ _)))
    refine sum_le_sum fun r hr => (flow_bound u i r).trans ?_
    have := mem_range.mp hr
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => localSq_nonneg _ _)) (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h₁.trans ?_)
  exact mul_le_mul h₂ h₃ (by positivity) (zero_le_one.trans (H_one _))

/-- The last layer is uniform on an entire cyclic diagonal. -/
theorem spread (u : Tor M → Plane) (i : Tor M) :
    ‖layer u i (M-1) - u i‖ ^ 2 ≤ H M * (2 * gradSq u) :=
  spread_to u i le_rfl

end LJ.Exp.Pinned
