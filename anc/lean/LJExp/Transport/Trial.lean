import LJExp.Transport.Exact

/-!
# Restricting the vibrational integral to the region of exact interactions

Use the two coordinate projections and both signs for each of the two
generators of the period group. A union bound costs `8M²` before taking
the logarithm. The bound on the log integral per site has no such factor.
-/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Transport
open LJ LJ.Local

variable {M : ℕ} [NeZero M] {m n κ β ℓ h c r : ℝ} {χ : ℝ → ℝ}

private lemma union_integral {E J : Type*} [MeasurableSpace E] {μ : Measure E}
    [Fintype J] {f : E → ℝ} (hi : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    {A : Set E} (hm : MeasurableSet A) (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hsub : A ⊆ ⋃ j, B j) {D : ℝ} (h : ∀ j, ∫ x in B j, f x ∂μ ≤ D) :
    ∫ x in A, f x ∂μ ≤ Fintype.card J * D := by
  classical
  have hj (j : J) (_ : j ∈ Finset.univ) := hi.indicator (hB j)
  have hle (x) : A.indicator f x ≤ ∑ j, (B j).indicator f x := by
    have h0 (j : J) (_ : j ∈ Finset.univ) := indicator_nonneg (s := B j) (fun y _ => hp y) x
    by_cases hx : x ∈ A
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hsub hx)
      refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_univ j))
      rw [indicator_of_mem hx, indicator_of_mem hxj]
    · rw [indicator_of_notMem hx]; exact Finset.sum_nonneg h0
  rw [← integral_indicator hm]
  refine (integral_mono (hi.indicator hm) (integrable_finsetSum _ hj) hle).trans ?_
  rw [integral_finsetSum _ hj, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => by rw [integral_indicator (hB j)]; exact h j

/-- Quantitative midpoint coercivity for each nearest-neighbour difference. -/
def EdgeBound (K : (Torus M → Plane) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Torus M) (b : Bool) (x y : Torus M → Plane),
    c * ‖(x (i + axis b) - x i) - (y (i + axis b) - y i)‖ ^ 2 ≤
      K x + K y - 2 * K ((2 : ℝ)⁻¹ • (x + y))

private def proj (k : Fin 2) (s : Bool) : Plane →L[ℝ] ℝ :=
  if s then EuclideanSpace.proj k else -(EuclideanSpace.proj k)

private lemma proj_le (z : Plane) (k : Fin 2) (s : Bool) :
    |proj k s z| ≤ ‖z‖ := by
  cases s <;> simpa [proj] using abs_coord_le z k

private lemma large_proj {z : Plane} (h : r < ‖z‖) :
    ∃ k s, r / 2 ≤ proj k s z := by
  by_contra! hc
  have h1 := norm_le_of_coord (v := z) (c := r / 2) fun k => by
    have h2 : z k < r / 2 := hc k true
    have h3 : -z k < r / 2 := hc k false
    exact abs_le.mpr ⟨by linarith, h2.le⟩
  linarith

theorem bad_edges (hK : Continuous (torusK m n χ κ β ℓ h (M := M)))
    (hZ : Integrable fun x : Torus M → Plane => Real.exp (-torusK m n χ κ β ℓ h x))
    (hc : 0 < c) (hr : 0 ≤ r) (hmid : EdgeBound (torusK m n χ κ β ℓ h (M := M)) c) :
    ∫ x in (goodSet M r)ᶜ, Real.exp (-torusK m n χ κ β ℓ h x) ≤
      8 * (M : ℝ) ^ 2 * (Real.exp (-c * (r / 2) ^ 2) *
        ∫ x : Torus M → Plane, Real.exp (-torusK m n χ κ β ℓ h x)) := by
  let J := Torus M × Bool × Fin 2 × Bool
  let B := fun j : J => {x : Torus M → Plane |
    r / 2 ≤ proj j.2.2.1 j.2.2.2 (x (j.1 + axis j.2.1) - x j.1)}
  have hJ : (Fintype.card J : ℝ) = 8 * (M : ℝ) ^ 2 := by
    simp [J, Torus, ZMod.card]; ring
  have hB (j) : MeasurableSet (B j) :=
    measurableSet_le measurable_const ((proj _ _).continuous.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  rw [← hJ]
  refine union_integral hZ (fun _ => (Real.exp_pos _).le) (measurable_goodSet M r).compl B hB ?_ ?_
  · intro x hx
    change ¬ ∀ i b, ‖x (i + axis b) - x i‖ ≤ r at hx
    push Not at hx
    obtain ⟨i, b, h₁⟩ := hx
    obtain ⟨k, s, h₂⟩ := large_proj h₁
    exact mem_iUnion.mpr ⟨(i,b,k,s), h₂⟩
  · rintro ⟨i,b,k,s⟩
    refine bond_tail i (i + axis b) (proj k s) hK hZ hc (show 0 ≤ r / 2 by positivity) ?_
    intro x y
    rw [← map_sub, ← sq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (proj_le _ _ _) 2)
      hc.le).trans (hmid i b x y)

private lemma log_loss {X Y a : ℝ} (hX : 0 < X) (ha : a ≤ 1 / 2)
    (h : X - Y ≤ a * X) (hY : Y ≤ X) :
    0 ≤ Real.log X - Real.log Y ∧ Real.log X - Real.log Y ≤ 2 * a := by
  have hy : X / 2 ≤ Y := by nlinarith
  have hy' : 0 < Y := by linarith
  have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hY).trans h) hX
  refine ⟨sub_nonneg.mpr (Real.log_le_log hy' hY), ?_⟩
  rw [← Real.log_div hX.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hX hy')).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy']
  nlinarith

theorem log_restriction (hK : Continuous (torusK m n χ κ β ℓ h (M := M)))
    (hZ : Integrable fun x : Torus M → Plane => Real.exp (-torusK m n χ κ β ℓ h x))
    (hc : 0 < c) (hr : 0 ≤ r) (hmid : EdgeBound (torusK m n χ κ β ℓ h (M := M)) c)
    (hsize : 8 * (M : ℝ) ^ 2 * Real.exp (-c * (r / 2) ^ 2) ≤ 1 / 2) :
    let p := fun x : Torus M → Plane => Real.exp (-torusK m n χ κ β ℓ h x)
    0 ≤ Real.log (∫ x, p x) - Real.log (∫ x in goodSet M r, p x) ∧
    Real.log (∫ x, p x) - Real.log (∫ x in goodSet M r, p x) ≤
      16 * (M : ℝ) ^ 2 * Real.exp (-c * (r / 2) ^ 2) := by
  intro p
  have hp : 0 < ∫ x, p x := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hZ).mpr ?_
    simp [Function.support, Real.exp_ne_zero]
  have h1 := bad_edges hK hZ hc hr hmid
  rw [setIntegral_compl (measurable_goodSet M r) hZ, ← mul_assoc] at h1
  obtain ⟨h2, h3⟩ := log_loss hp hsize h1 (setIntegral_le_integral hZ
    (ae_of_all _ fun _ => (Real.exp_pos _).le))
  exact ⟨h2, h3.trans_eq (by ring)⟩

end LJ.Exp.Transport
