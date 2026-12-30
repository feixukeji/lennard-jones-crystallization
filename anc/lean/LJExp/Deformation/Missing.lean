import LJExp.Deformation.Kept

/-! # Summing the cost of bonds outside the local charts

Use a convolution of two summable kernels. For a bond of length `r`
outside a chart, one endpoint lies within `A r` of a pin. Split the
power `n+2` equally between the bond and the path to that pin.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Low
variable {I : Type} [Fintype I] {y : I → Plane} {A n : ℝ}

def outside (A : ℝ) (K : Finset I) (y : I → Plane) (i j : I) :=
  ∃ k ∈ K, ‖y i-y k‖ ≤ A*‖y j-y i‖

def missing (n A : ℝ) (K : Finset I) (y : I → Plane) (i j : I) :=
  if outside A K y i j then weight n (length y i j) else 0

omit [Fintype I] in
lemma missing_nn (n A : ℝ) (K : Finset I) (y : I → Plane) (i j : I) :
    0 ≤ missing n A K y i j := by
  have := aLJ_pos
  unfold missing length weight; split <;> positivity

private lemma split_power (hn : 2 < n) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z : Plane, aLJ/2 ≤ ‖x‖ → ‖z‖ ≤ A*‖x‖ →
      weight n (‖x‖/aLJ) ≤ C * dcy ((n+2)/2) x * dcy ((n+2)/2) z := by
  let p := (n+2)/2
  let b := 2 + A*aLJ
  have hl := aLJ_pos
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(b^p)^2,by positivity,fun x z hx hz => ?_⟩
  have hx' : 0 < ‖x‖ := (half_pos hl).trans_le hx
  let d := ‖x‖/aLJ
  have hd : 0 < d := div_pos hx' hl
  have h₀ : 1/2 ≤ d := by unfold d; rw [le_div_iff₀ hl]; linarith
  have e : b*d = 2*d+A*‖x‖ := by unfold b d; field_simp
  have h (w : Plane) (hw : ‖w‖ ≤ A*‖x‖) : d^(-p) ≤ b^p * dcy p w := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < b^(-p))
    rw [← Real.mul_rpow hb.le hd.le,← mul_assoc,← Real.rpow_add hb,neg_add_cancel,
      Real.rpow_zero,one_mul,dcy]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by unfold p; linarith)
  have h₁ := h x (le_mul_of_one_le_left hx'.le ha)
  have h₂ := h z hz
  have he : weight n d = d^(-p)*d^(-p) := by
    rw [weight,← Real.rpow_two d,← Real.rpow_sub hd,← Real.rpow_add hd]
    congr 1; unfold p; ring
  rw [he]
  exact (mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (by positivity) (dcy_pos _ _).le)).trans_eq
    (by unfold p; ring)

theorem missing_sum (hn : 2 < n) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] (K : Finset I) (y : I → Plane),
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∑ i, ∑ j ∈ univ.erase i, missing n A K y i j ≤ C*K.card := by
  let p := (n+2)/2
  have hp : 2 < p := by unfold p; linarith
  obtain ⟨B,hB,h⟩ := split_power hn ha
  obtain ⟨D,hD,hd⟩ := Comparison.decay_separated hp (half_pos aLJ_pos)
  refine ⟨B*D*D,by positivity,?_⟩
  intro I inst K y hs
  let f := fun i j => dcy p (y j-y i)
  let g := fun i => ∑ k ∈ K, f k i
  have hf (i j) : 0 ≤ f i j := (dcy_pos _ _).le
  have hg (i) : 0 ≤ g i := sum_nonneg fun _ _ => hf _ _
  have h₁ (S : Finset I) (i : I) : ∑ j ∈ S, f i j ≤ D :=
    hd S y (fun a _ b _ hab => hs _ _ hab) (y i)
  have h₂ (i : I) : ∑ j ∈ univ.erase i, missing n A K y i j ≤ B*D*g i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁ (univ.erase i) i) hB.le) (hg i))
    conv_rhs => lhs; rw [mul_sum]
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [missing]
    split
    · rename_i he
      obtain ⟨k,hk,he⟩ := he
      exact (h _ _ (hs j i (mem_erase.mp hj).1) he).trans (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun k => f k i) (fun _ _ => hf _ _) hk) (mul_nonneg hB.le (hf _ _)))
    exact mul_nonneg (mul_nonneg hB.le (hf _ _)) (hg _)
  refine (sum_le_sum (fun i _ => h₂ i)).trans ?_
  rw [← mul_sum, mul_assoc (B*D)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hB hD).le
  unfold g
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => h₁ univ i)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

omit [Fintype I] in
lemma outside_of_either (K : Finset I) {i j : I}
    (h : outside A K y i j ∨ outside A K y j i) : outside (A+1) K y i j := by
  rcases h with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · exact ⟨k,hk,by linarith [norm_nonneg (y j-y i)]⟩
  · rw [norm_sub_rev (y i) (y j)] at he
    have h' := norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (y k)
    rw [norm_sub_rev (y i) (y j)] at h'
    exact ⟨k,hk,by linarith⟩

end LJ.Exp.Deformation
