import LJExp.Labels.Mean

/-! # Physical coordinates and arbitrary spacing

Use exactly the normalisation of `LJ.Exp.Finite.hexCount`. A common
change of scale preserves relative errors and commutes with the mean.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop} {x y : ι → Plane} {ℓ τ t q R ε C B : ℝ}
  {w : Bits}

/-- Squares of any orientation, including their boundary. -/
def Square (C B : ℝ) (x : ι → Plane) :=
  ∃ z : Plane, ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ i j, |Q (x i-z) j| ≤ C*B/2

lemma Square.bounded (hx : Square C B x) (hC : 0 ≤ C) (hB : 1 ≤ B) : Bounded C B x := by
  obtain ⟨z,Q,hz⟩ := hx
  refine ⟨z,fun i => ?_⟩
  have hb : 0 < B := by linarith
  rw [← Q.norm_map (x i-z)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_coord]
  have h (j) := pow_le_pow_left₀ (abs_nonneg _) (hz i j) 2
  simp only [sq_abs] at h
  linarith [h 0,h 1,sq_nonneg (C*B)]

lemma resc_norm (ha : 0 < ℓ) (x : ι → Plane) (i j : ι) :
    ‖Gen.resc ℓ x i - Gen.resc ℓ x j‖ = aLJ/ℓ * ‖x i - x j‖ := by
  unfold Gen.resc
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (div_pos aLJ_pos ha).le]

lemma border_physical (ha : 0 < ℓ) (x : ι → Plane) (i : ι) :
    border τ R (Gen.resc ℓ x) i ↔
      ∃ j, ¬ Hexagonal τ (Gen.resc ℓ x) j ∧ ‖x i-x j‖ ≤ R*ℓ := by
  unfold border
  have h : R*aLJ = aLJ/ℓ * (R*ℓ) := by field_simp
  simp only [resc_norm ha,h,mul_le_mul_iff_right₀ (div_pos aLJ_pos ha)]

lemma near_physical (ha : 0 < ℓ) (x : ι → Plane) (i : ι) :
    near (Gen.resc ℓ x) K R i ↔ ∃ j, ¬K j ∧ ‖x i-x j‖ ≤ R*ℓ := by
  unfold near
  have h : R*aLJ = aLJ/ℓ * (R*ℓ) := by field_simp
  simp only [resc_norm ha,h,mul_le_mul_iff_right₀ (div_pos aLJ_pos ha)]

lemma Bounded.resc (hx : Bounded C B x) (ha : 0 < ℓ) :
    Bounded (aLJ/ℓ*C) B (Gen.resc ℓ x) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨(aLJ/ℓ) • z,fun i => ?_⟩
  rw [Gen.resc,← smul_sub,norm_smul,Real.norm_of_nonneg (div_pos aLJ_pos ha).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz i) (div_pos aLJ_pos ha).le

lemma physical_relative (ha : 0 < ℓ) (h : Relative ε (Gen.resc ℓ x) (Gen.resc ℓ y)) :
    Relative ε x y := by
  intro i j
  have h1 := h i j
  rw [resc_norm ha] at h1
  unfold Gen.resc at h1
  rw [← smul_sub,← smul_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (div_pos aLJ_pos ha).le,mul_left_comm ε] at h1
  exact (mul_le_mul_iff_right₀ (div_pos aLJ_pos ha)).mp h1

lemma scaled_same (hf : Same K x y) (ℓ : ℝ) : Same K (Gen.resc ℓ x) (Gen.resc ℓ y) :=
  fun i hi => congrArg ((aLJ/ℓ) • ·) (hf i hi)

variable [Fintype ι]

def Physical (K : ι → Prop) (ℓ τ t R ε : ℝ) (w : Bits) (x : ι → Plane) :=
  Labelled K τ t R ε w (Gen.resc ℓ x)

lemma physical_borel (K : ι → Prop) (ℓ τ t R ε : ℝ) (w : Bits) :
    MeasurableSet {x | Physical K ℓ τ t R ε w x} := by
  have hm : Measurable (fun x : ι → Plane => Gen.resc ℓ x) :=
    measurable_pi_iff.mpr fun i => (measurable_const (a := aLJ/ℓ)).smul (measurable_pi_apply i)
  exact hm (labelled_borel K τ t R ε w)

lemma Physical.relative (hx : Physical K ℓ τ t R ε w x) (hy : Physical K ℓ τ t R ε w y)
    (h : Parameters τ t q R ε) (ha : 0 < ℓ) (hf : Same K x y) : Relative ε x y :=
  physical_relative ha (Labelled.relative hx hy h (scaled_same hf _))

theorem physical_mean (ha : 0 < ℓ) (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hx : Physical K ℓ τ t R ε w x) (hb : Bounded C B x)
    {P : Measure (ι → Plane)} [IsProbabilityMeasure P]
    (hp : ∀ᵐ z ∂P, Physical K ℓ τ t R ε w z ∧ Same K x z) :
    AtMean K τ t q R ε (aLJ/ℓ*C) B w (Gen.resc ℓ x) (Gen.resc ℓ (∫ z, z ∂P)) ∧
    Relative ε x (∫ z, z ∂P) ∧ Relative (ε/(1-ε)) (∫ z, z ∂P) x := by
  let E : (ι → Plane) ≃ᵐ (ι → Plane) :=
    (Homeomorph.smulOfNeZero (aLJ/ℓ) (div_pos aLJ_pos ha).ne').toMeasurableEquiv
  have h1 : ∀ᵐ z ∂P.map E, Labelled K τ t R ε w z ∧ Same K (Gen.resc ℓ x) z :=
    E.measurableEmbedding.ae_map_iff.mpr (hp.mono fun _ hz => ⟨hz.1,scaled_same hz.2 ℓ⟩)
  have he : (∫ z, z ∂P.map E) = Gen.resc ℓ (∫ z, z ∂P) :=
    (integral_map_equiv E (fun z => z)).trans (integral_smul (aLJ/ℓ) (fun z => z))
  have hm := labelled_mean h hB (mul_nonneg (div_pos aLJ_pos ha).le hC) hx (hb.resc ha) h1
  rw [he] at hm
  exact ⟨hm,physical_relative ha hm.forward,physical_relative ha hm.backward⟩

end LJ.Exp.Labels
