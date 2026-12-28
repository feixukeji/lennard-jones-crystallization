import LJExp.Pinned.Boundary

/-! # Averaged cost of splicing an exterior sample into a free field

Charge a directed bond to its starting site. At a crossing, bound the
three bond terms by point squares. Averaging over translations turns
each exterior square into the same sum over all torus sites.
-/

open Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] (P : Tor M → Prop) [DecidablePred P]
variable {m n κ β ℓ A : ℝ} {χ : ℝ → ℝ}

def paste (x : Field P) (u : Tor M → Plane) (t : Tor M) :=
  splice P x (take (outside P) t u)

omit [NeZero M] in
private lemma single (W : Plane → ℝ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ z, |W z| ≤ a * ‖z‖^2)
    (x : Field P) (u : Tor M → Plane) (t i j : Tor M) :
    W (paste P x u t j - paste P x u t i) ≤
      W (extend P x j - extend P x i) + (if P i then 0 else W (u (j+t)-u (i+t))) +
      4 * (a * jump P i j) * ((‖extend P x i‖^2 + ‖extend P x j‖^2) +
        (‖u (i+t)‖^2 + ‖u (j+t)‖^2)) := by
  have h₀ : W 0 = 0 := abs_nonpos_iff.mp (by simpa using h 0)
  have hh (p q : Plane) := abs_le.mp ((h (p-q)).trans
    (mul_le_mul_of_nonneg_left (norm_sq_sub_le p q) ha))
  by_cases hi : P i <;> by_cases hj : P j
  · simp [paste,splice,extend,jump,hi,hj]
  · rw [jump,ite_eq_right (show ¬(P i ↔ P j) from fun h => hj (h.mp hi))]
    simp only [paste,splice,extend,take,hi,hj,dite_true,dite_false,ite_true,Pi.zero_apply,norm_zero]
    have h₁ := hh (u (j+t)) (x ⟨i,hi⟩)
    have h₂ := hh 0 (x ⟨i,hi⟩)
    rw [norm_zero] at h₂
    linarith [mul_nonneg ha (sq_nonneg ‖u (i+t)‖), mul_nonneg ha (sq_nonneg ‖u (j+t)‖)]
  · rw [jump,ite_eq_right (show ¬(P i ↔ P j) from fun h => hi (h.mpr hj))]
    simp only [paste,splice,extend,take,hi,hj,dite_true,dite_false,ite_false,Pi.zero_apply,norm_zero]
    have h₁ := hh (x ⟨j,hj⟩) (u (i+t))
    have h₂ := hh (x ⟨j,hj⟩) 0
    have h₃ := hh (u (j+t)) (u (i+t))
    rw [norm_zero] at h₂
    linarith [mul_nonneg ha (sq_nonneg ‖u (j+t)‖)]
  · simp [paste,splice,extend,jump,take,hi,hj,h₀]

private lemma row (W : Plane → ℝ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ z, |W z| ≤ a * ‖z‖^2)
    (x : Field P) (u : Tor M → Plane) (v : NZ) (i : Tor M) :
    ∑ t, W (diff (paste P x u t) v.1 i) ≤ (M:ℝ)^2 * W (diff (extend P x) v.1 i) +
      (if P i then 0 else ∑ j, W (diff u v.1 j)) +
      4 * (a * jump P i (i+offset M v.1)) *
        ((M:ℝ)^2 * (‖extend P x i‖^2 + ‖extend P x (i+offset M v.1)‖^2) + 2 * massSq u) := by
  refine (sum_le_sum fun t _ => single P W ha h x u t i (i+offset M v.1)).trans_eq ?_
  have h₁ (j : Tor M) : ∑ t, ‖u (j+t)‖^2 = massSq u :=
    Equiv.sum_comp (Equiv.addLeft j) (fun z => ‖u z‖^2)
  have h₂ : ∑ t, (if P i then 0 else W (u (i+offset M v.1+t)-u (i+t))) =
      if P i then 0 else ∑ j, W (diff u v.1 j) := by
    by_cases hi : P i
    · simp [hi]
    simp only [hi,ite_false,add_right_comm i (offset M v.1)]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun z => W (diff u v.1 z))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib
    (f := fun t => ‖u (i+t)‖^2), h₁,h₁,h₂,sum_const,sum_const,card_univ,card_tor,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow, ← two_mul]
  rfl

lemma sum_out (a : ℝ) : ∑ i, (if P i then 0 else a) = count (outside P) * a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h₁ (i : Subtype P) : (if P i.1 then 0 else a) = 0 := ite_eq_left i.2
  have h₂ (i : Subtype (outside P)) : (if P i.1 then 0 else a) = a := ite_eq_right i.2
  simp only [h₁,h₂,sum_const_zero,zero_add,sum_const,card_univ,nsmul_eq_mul,count]

lemma paste_mass (x : Field P) (u : Tor M → Plane) :
    ∑ t, massSq (paste P x u t) =
      (M:ℝ)^2 * massSq (extend P x) + count (outside P) * massSq u := by
  have h (i : Tor M) : ∑ t, ‖paste P x u t i‖^2 =
      (M:ℝ)^2 * ‖extend P x i‖^2 + if P i then 0 else massSq u := by
    by_cases hi : P i
    · simp only [paste,splice,extend,hi,dite_true,ite_true,add_zero,sum_const,card_univ,
        card_tor,nsmul_eq_mul,Nat.cast_pow]
    simp only [paste,splice,extend,take,hi,dite_false,ite_false,Pi.zero_apply,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun z => ‖u z‖^2)
  conv_lhs => unfold massSq; rw [sum_comm]
  simp only [h, sum_add_distrib, ← mul_sum, sum_out]
  rfl

theorem splice_energy (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (x : Field P) (u : Tor M → Plane) :
    ∑ t, Vibration.energy m n χ κ β ℓ M (paste P x u t) ≤
      count (outside P) * Vibration.energy m n χ κ β ℓ M u +
      (M:ℝ)^2 * (Kper m n χ κ β ℓ M (extend P x) +
        (2 * face P n A x + mass M / 2 * massSq (extend P x))) +
      4 * A * crossing P n * massSq u := by
  let W := fun v : NZ => Wz m n χ κ β (triPoint ℓ v.1)
  have h₁ := sum_le_sum (s := cut M) fun v _ => sum_le_sum (s := univ) fun i _ =>
    row P (W v) (mul_nonneg hA (wt_pos n v).le) (hw v) x u v i
  have e : ∑ v ∈ cut M, ∑ i, ∑ t, W v (diff (paste P x u t) v.1 i) =
      ∑ t, ∑ v ∈ cut M, ∑ i, W v (diff (paste P x u t) v.1 i) := by
    rw [sum_comm (s := univ) (t := cut M)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e] at h₁
  have h₂ (v : NZ) (i : Tor M) :
      4 * (A * Vibration.wt n v * jump P i (i+offset M v.1)) *
        ((M:ℝ)^2 * (‖extend P x i‖^2 + ‖extend P x (i+offset M v.1)‖^2) + 2 * massSq u) =
      (4*(M:ℝ)^2) * (A * Vibration.wt n v * jump P i (i+offset M v.1) *
        (‖extend P x i‖^2 + ‖extend P x (i+offset M v.1)‖^2)) +
      (8*A*massSq u) * (Vibration.wt n v * jump P i (i+offset M v.1)) := by ring
  simp only [h₂, sum_add_distrib, sum_out, ← mul_sum] at h₁
  simp only [Vibration.energy,Kper_eq,sum_add_distrib,← sum_div,← mul_sum,paste_mass]
  simp only [face,crossing,← mul_sum]
  unfold W at h₁
  linarith only [h₁]

end LJ.Exp.Pinned
