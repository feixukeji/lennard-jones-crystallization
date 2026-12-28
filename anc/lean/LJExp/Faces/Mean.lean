import LJExp.Faces.Trim

/-!
# Application inside a labelled class

The support lies in one common square. We prove that its mean lies in
the closed square, then use `Labels.physical_mean`. No geometric assumption
on the resulting mean is required.
-/

open MeasureTheory Set Filter
open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Physical Parameters Bits Same lCount kCount strain)

variable {ι : Type} [Fintype ι] {K : ι → Prop} {ℓ τ t q R ε L : ℝ} {w : Bits}
  {X : ι → Plane} {P : Measure (ι → Plane)} [IsProbabilityMeasure P]

def inBox (z : Plane) (U : Plane ≃ₗᵢ[ℝ] Plane) (L : ℝ) : Set (ι → Plane) :=
  {x | ∀ i j, |U (x i-z) j| ≤ L/2}

omit [Fintype ι] in
lemma convex_inBox (z : Plane) (U : Plane ≃ₗᵢ[ℝ] Plane) (L : ℝ) :
    Convex ℝ (inBox z U L (ι := ι)) := by
  intro x hx y hy a b ha hb hab i j
  have he : (a • x + b • y) i - z = a • (x i-z) + b • (y i-z) := by
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_sub,smul_sub,sub_add_sub_comm,
      ← add_smul,hab,one_smul]
  rw [he,map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,abs_le]
  exact convex_Icc _ _ (abs_le.mp (hx i j)) (abs_le.mp (hy i j)) ha hb hab

lemma mean_square (hL : 0 ≤ L) {z : Plane} {U : Plane ≃ₗᵢ[ℝ] Plane}
    (hs : ∀ᵐ x ∂P, x ∈ inBox z U L) :
    Labels.Square 1 L (∫ x, x ∂P) := by
  have hc : IsClosed (inBox z U L (ι := ι)) := by
    simp only [inBox,ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
    exact ((Local.continuous_coord j).comp (U.continuous.comp
      ((continuous_apply i).sub continuous_const))).abs
  have hi : Integrable (fun x => x) P := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (L + ‖z‖) ?_
    filter_upwards [hs] with x hx
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ L + ‖z‖)).mpr fun i => ?_
    have hd := Local.norm_le_of_coord (v := U (x i - z)) (hx i)
    rw [U.norm_map] at hd
    have hu := norm_sub_le_norm_sub_add_norm_sub (x i) z 0
    rw [sub_zero,sub_zero] at hu
    exact hu.trans (by linarith only [hd])
  have hm := (convex_inBox z U L).integral_mem (f := fun x : ι → Plane => x) hc hs hi
  exact ⟨z,U,by rw [one_mul]; exact hm⟩

theorem labelled_comparison (ha : 0 < ℓ) (h : Parameters τ t q R ε)
    (hx : Physical K ℓ τ t R ε w X)
    (hp : ∀ᵐ x ∂P, Physical K ℓ τ t R ε w x ∧ Same K X x)
    (hL : 0 ≤ L) {z : Plane} {U : Plane ≃ₗᵢ[ℝ] Plane}
    (hs : ∀ᵐ x ∂P, x ∈ inBox z U L) :
    let Y := ∫ x, x ∂P
    let A := trimmedArea ℓ t q K X Y
    let JY := fullJ ℓ q Y
    let Z := Labels.restrictTo t (Gen.resc ℓ X) Y
    A = freeArea ℓ q K Y ∧ 0 ≤ JY - A ∧ JY - A ≤ 2 * kCount K ∧
    JY ≤ (√3/2 * ℓ^2)⁻¹ * L^2 ∧ A ≤ (√3/2 * ℓ^2)⁻¹ * L^2 ∧
    |A - lCount K - (1/3) * radial ℓ Y (free K) (select ℓ q Y)| ≤
      strain q (Gen.resc ℓ Y) + (kCount K : ℝ)/20 ∧
    strain q (Gen.resc ℓ Z) ≤ strain q (Gen.resc ℓ Y) + 39*q^2 * Labels.failures t (Gen.resc ℓ X) := by
  have hb : Labels.Bounded ‖X‖ 1 X := by
    refine ⟨0, fun i => ?_⟩
    rw [sub_zero,mul_one]
    exact norm_le_pi_norm X i
  have hm := (Labels.physical_mean ha h le_rfl (norm_nonneg _) hx hb hp).1
  have hk : K = Labels.border τ R (Gen.resc ℓ X) := Labels.Labelled.border_eq hx
  exact ⟨trim_eq h hm hk, trimmed_comparison h hm ha hk hL (mean_square hL hs)⟩

/-- In the expansion regime only the positive part of the combined
coefficient is needed. Here `b` stands for `β g_t`, and `s` for `s_t`. -/
lemma pressure_term {A J k V : ℝ} (hA : 0 ≤ A)
    (h1 : 0 ≤ J-A) (h2 : J-A ≤ 2*k) (hJ : J ≤ V) (b s : ℝ) :
    b * J + s * (A + k) ≤ max (b+s) 0 * V + |s| * k := by
  have hj : 0 ≤ J := by linarith
  have h3 := (mul_le_mul_of_nonneg_right (le_max_left (b+s) 0) hj).trans
    (mul_le_mul_of_nonneg_left hJ (le_max_right _ _))
  have he : |A + k - J| ≤ k := abs_le.mpr ⟨by linarith,by linarith⟩
  have h4 := (le_abs_self (s * (A+k-J))).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg s)))
  linarith only [h3,h4]

end LJ.Exp.Faces
