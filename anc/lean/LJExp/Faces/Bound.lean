import LJExp.Faces.Overlap

/-!
# Area occupied by good stars

The set of centres is arbitrary. The ambient configuration need not
be separated. The bound counts every corner of every selected star,
including triangles with one or two bad rim vertices.
-/

open Function Set MeasureTheory
open scoped Classical ENNReal Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag)

variable {ι : Type} {x : ι → Plane} {ν : Fan ι} {F : Finset ι} {ℓ q L : ℝ}

def occupied (x : ι → Plane) (F : Finset ι) (ν : Fan ι) : ℝ :=
  (∑ i ∈ F, ∑ b : Fin 6, area (x i) (x (ν i b)) (x (ν i (b+1)))) / 3

/-- The dimensionless `𝒜_F`, in units of a triangular lattice cell. -/
def normalized (ℓ : ℝ) (x : ι → Plane) (F : Finset ι) (ν : Fan ι) :=
  occupied x F ν / (√3/2 * ℓ^2)

lemma occupied_nonneg (x : ι → Plane) (F : Finset ι) (ν : Fan ι) : 0 ≤ occupied x F ν := by
  unfold occupied area; positivity

lemma sum_area (ha : 0 < ℓ) (h : FansOn ℓ q x F ν) (T : Finset (Flag ι))
    (ht : ∀ z ∈ T, z.1 ∈ F) :
    ENNReal.ofReal (∑ z ∈ T, weight x ν z) =
      ∫⁻ p, ((T.filter fun z => p ∈ face x ν z).card : ℝ≥0∞) := by
  let f := fun z : Flag ι => (face x ν z).indicator (1 : Plane → ℝ≥0∞)
  have hf (z) (hz : z ∈ T) : MeasurableSet (face x ν z) := by
    have hg := h z.1 (ht z hz)
    exact (inside_open ((Labels.cross_iff ha _ _ _ _).mp (hg.ccw z.2))).measurableSet
  have e (p : Plane) : ((T.filter fun z => p ∈ face x ν z).card : ℝ≥0∞) = ∑ z ∈ T, f z p := by
    simp only [f,indicator,Pi.one_apply,Finset.sum_boole]
  simp_rw [e]
  rw [lintegral_finsetSum T (f := f) (fun z hz =>
      (show Measurable (1 : Plane → ℝ≥0∞) from measurable_const).indicator (hf z hz)),
    ENNReal.ofReal_sum_of_nonneg (fun z _ => by unfold weight area; positivity)]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold f
  rw [lintegral_indicator_one (hf z hz)]
  exact (volume_inside _ _ _).symm

theorem convex_area (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν)
    {Q : Set Plane} (hc : Convex ℝ Q) (hm : MeasurableSet Q) (hx : ∀ i, x i ∈ Q) :
    ENNReal.ofReal (occupied x F ν) ≤ volume Q := by
  let T := F ×ˢ (Finset.univ : Finset (Fin 6))
  have hint : ∀ p, ((T.filter fun z => p ∈ face x ν z).card : ℝ≥0∞) ≤
      Q.indicator (fun _ => (3 : ℝ≥0∞)) p := by
    intro p
    by_cases hp : p ∈ Q
    · rw [indicator_of_mem hp]
      exact_mod_cast multiplicity ha hq h p
    have he : (T.filter fun z => p ∈ face x ν z) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => hp ?_
      exact inside_convex hc (hx _) (hx _) (hx _) (show p ∈ face x ν z from (Finset.mem_filter.mp hz).2)
    rw [indicator_of_notMem hp,he,Finset.card_empty,Nat.cast_zero]
  have h1 := lintegral_mono (μ := volume) hint
  rw [← sum_area ha h T (fun _ hz => (Finset.mem_product.mp hz).1),
    lintegral_indicator hm, setLIntegral_const] at h1
  have he : ENNReal.ofReal (occupied x F ν) * 3 = ENNReal.ofReal (∑ z ∈ T, weight x ν z) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (occupied_nonneg _ _ _), occupied, div_mul_cancel₀ _ (by norm_num)]
    rw [Finset.sum_product]; rfl
  rw [← he, mul_comm] at h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp h1

theorem convex_area_real (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν)
    {Q : Set Plane} (hc : Convex ℝ Q) (hm : MeasurableSet Q) (hf : volume Q ≠ ∞)
    (hx : ∀ i, x i ∈ Q) :
    occupied x F ν ≤ (volume Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hf).mp (convex_area ha hq h hc hm hx)

private lemma square_container {z : Plane} {U : Plane ≃ₗᵢ[ℝ] Plane} (hL : 0 ≤ L)
    (h : ∀ i j, |U (x i - z) j| ≤ L/2) :
    ∃ Q : Set Plane, Convex ℝ Q ∧ MeasurableSet Q ∧ volume Q = ENNReal.ofReal (L^2) ∧
      ∀ i, x i ∈ Q := by
  let S := {p : Plane | ∀ j, p j ∈ Icc (-(L/2)) (L/2)}
  let Q := (fun p => U (p-z)) ⁻¹' S
  have hm : MeasurableSet S := by
    change MeasurableSet {p : Plane | ∀ j, p j ∈ Icc (-(L/2)) (L/2)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => Local.measurable_coord j measurableSet_Icc
  refine ⟨Q, ?_, hm.preimage (by fun_prop), ?_, fun i j => abs_le.mp (h i j)⟩
  · intro p hp w hw s t hs ht hst j
    change U (s • p + t • w - z) j ∈ Icc _ _
    have he : s • p + t • w - z = s • (p-z) + t • (w-z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [he, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    exact convex_Icc _ _ (hp j) (hw j) hs ht hst
  · change volume ((fun p => p-z) ⁻¹' (U ⁻¹' S)) = _
    rw [(measurePreserving_sub_right volume z).measure_preimage
      (hm.preimage U.continuous.measurable).nullMeasurableSet,
      U.measurePreserving.measure_preimage hm.nullMeasurableSet]
    have e : S = (fun p : Plane => (p : Fin 2 → ℝ)) ⁻¹' univ.pi (fun _ => Icc (-(L/2)) (L/2)) := by
      ext p; exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩
    rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Icc, show L/2 - -(L/2) = L by ring, ← ENNReal.ofReal_pow hL]

/-- Closed square of arbitrary orientation, with all six sectors at
every chosen centre. No triangulation hypothesis or boundary buffer. -/
theorem square_area (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν)
    (hL : 0 ≤ L) (hx : Labels.Square 1 L x) :
    (∑ i ∈ F, ∑ b : Fin 6, area (x i) (x (ν i b)) (x (ν i (b+1)))) / 3 ≤ L^2 := by
  obtain ⟨z,U,hx⟩ := hx
  rw [one_mul] at hx
  obtain ⟨Q,hc,hm,hv,hQ⟩ := square_container hL hx
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp ((convex_area ha hq h hc hm hQ).trans hv.le)

theorem normalized_square (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν)
    (hL : 0 ≤ L) (hx : Labels.Square 1 L x) :
    normalized ℓ x F ν ≤ (√3/2 * ℓ^2)⁻¹ * L^2 := by
  rw [normalized, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (square_area ha hq h hL hx) (by positivity)

theorem at_density {m n t : ℝ} (ha : 0 < ell m n t) (hq : q ≤ 1/50)
    (h : FansOn (ell m n t) q x F ν) (hL : 0 ≤ L) (hx : Labels.Square 1 L x) :
    normalized (ell m n t) x F ν ≤ rT m n t * L^2 :=
  normalized_square ha hq h hL hx

def select (ℓ q : ℝ) (x : ι → Plane) : Fan ι := fun i =>
  if h : Local.Hexagonal q (Gen.resc ℓ x) i then h.choose else fun _ => i

lemma select_on (h : ∀ i ∈ F, Local.Hexagonal q (Gen.resc ℓ x) i) :
    FansOn ℓ q x F (select ℓ q x) := by
  intro i hi
  rw [select, dite_eq_left (h i hi)]
  exact (h i hi).choose_spec

def good [Fintype ι] (ℓ q : ℝ) (x : ι → Plane) :=
  Finset.univ.filter fun i => Exp.HexAt ℓ q (range x) (x i)

lemma good_fans [Fintype ι] (ha : 0 < ℓ) (hq : q ≤ 1/50) (hi : Injective x) :
    FansOn ℓ q x (good ℓ q x) (select ℓ q x) :=
  select_on fun i hi' => (Labels.hexagonal_iff ha hq hi i).mpr (Finset.mem_filter.mp hi').2

theorem all_good_area [Fintype ι] (ha : 0 < ℓ) (hq : q ≤ 1/50) (hi : Injective x)
    (hL : 0 ≤ L) (hx : Labels.Square 1 L x) :
    occupied x (good ℓ q x) (select ℓ q x) ≤ L^2 :=
  square_area ha hq (good_fans ha hq hi) hL hx

/-- An unlabelled finite set in the half-open square of the Gibbs definitions. -/
theorem finset_area (ha : 0 < ℓ) (hq : q ≤ 1/50) (Y : Finset Plane)
    {z : Plane} (hL : 0 ≤ L) (hY : ∀ y ∈ Y, y ∈ Local.square z L) :
    let x : Y → Plane := Subtype.val
    occupied x (good ℓ q x) (select ℓ q x) ≤ L^2 := by
  intro x
  have h := convex_area (Q := Local.square z L) ha hq
    (good_fans (x := x) ha hq Subtype.val_injective) (by
      intro p hp w hw s t hs ht hst j
      rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply]
      exact convex_Ico _ _ (hp j) (hw j) hs ht hst)
    (Local.measurableSet_square z L) (fun i => hY _ i.2)
  rwa [Local.volume_square z hL, ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)] at h

end LJ.Exp.Faces
