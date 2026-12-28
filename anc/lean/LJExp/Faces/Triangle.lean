import LJExp.Labels.Test
import LJLocal.GibbsConf

/-!
# Open triangles and their area

We use strictly positive barycentric weights. This removes all issues of
edge multiplicity in the later counting argument. The area calculation is
a linear change of variables from half an open unit square.
-/

open MeasureTheory Set
open scoped ENNReal Real

noncomputable section
namespace LJ.Exp.Faces

open Local (cross)

def area (a b c : Plane) := |cross (b - a) (c - a)| / 2

def inside (a b c : Plane) : Set Plane :=
  {p | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = a + (s • (b - a) + t • (c - a))}

lemma inside_convex {Q : Set Plane} (hQ : Convex ℝ Q) {a b c : Plane}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) : inside a b c ⊆ Q := by
  rintro p ⟨s,t,hs,ht,hst,rfl⟩
  have h : 0 < s+t := by positivity
  have h1 := hQ hb hc (div_nonneg hs.le h.le) (div_nonneg ht.le h.le)
    (by rw [← add_div, div_self h.ne'])
  have h2 := hQ ha h1 (show 0 ≤ 1 - (s+t) by linarith) h.le (by ring)
  rw [smul_add (s+t), smul_smul, smul_smul, mul_div_cancel₀ _ h.ne',
    mul_div_cancel₀ _ h.ne'] at h2
  convert h2 using 1
  module

private def half : Set Plane := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}

private lemma half_open : IsOpen half :=
  (isOpen_lt continuous_const (Local.continuous_coord 0)).inter
    ((isOpen_lt continuous_const (Local.continuous_coord 1)).inter
      (isOpen_lt ((Local.continuous_coord 0).add (Local.continuous_coord 1)) continuous_const))

private lemma diagonal_null : volume {p : Plane | p 0 + p 1 = 1} = 0 := by
  let f : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 + p 1
      map_add' := by intros; simp only [PiLp.add_apply]; ring
      map_smul' := by intros; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let e : Plane := EuclideanSpace.single 0 1
  have he : f e = 1 := by simp [f,e]
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro h
    have h' : e ∈ LinearMap.ker f := by rw [h]; trivial
    exact one_ne_zero (he.symm.trans h')
  have h : {p : Plane | p 0 + p 1 = 1} =
      (fun p => p + -e) ⁻¹' (LinearMap.ker f : Set Plane) := by
    ext p
    change f p = 1 ↔ f (p + -e) = 0
    rw [map_add, map_neg, he, ← sub_eq_add_neg, sub_eq_zero]
  rw [h, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hn

private lemma volume_half : volume half = ENNReal.ofReal (1/2) := by
  let S : Set Plane := {p | ∀ i, p i ∈ Ioo (0 : ℝ) 1}
  have hS : volume S = 1 := by
    have e : S = (fun p : Plane => (p : Fin 2 → ℝ)) ⁻¹' univ.pi (fun _ => Ioo (0 : ℝ) 1) := by
      ext p; simp [S]
    rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Ioo]
  let v : Plane := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let T := (fun p => v - p) ⁻¹' half
  have hT : volume T = volume half :=
    (Measure.measurePreserving_sub_left volume v).measure_preimage half_open.measurableSet.nullMeasurableSet
  have ht (p : Plane) : p ∈ T ↔ p 0 < 1 ∧ p 1 < 1 ∧ 1 < p 0 + p 1 := by
    change 0 < (v-p) 0 ∧ 0 < (v-p) 1 ∧ (v-p) 0 + (v-p) 1 < 1 ↔ _
    simp only [v, PiLp.sub_apply, sub_pos]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,by linarith⟩
  have hd : Disjoint half T := disjoint_left.mpr fun p hp hp' => hp.2.2.not_gt ((ht p).mp hp').2.2
  have hu : S = (half ∪ T) ∪ (S ∩ {p | p 0 + p 1 = 1}) := by
    ext p
    simp only [mem_union, mem_inter_iff, ht, half, mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy (p 0 + p 1) 1 with hl|he|hg
      · exact .inl (.inl ⟨(h 0).1,(h 1).1,hl⟩)
      · exact .inr ⟨h,he⟩
      · exact .inl (.inr ⟨(h 0).2,(h 1).2,hg⟩)
    · rintro ((⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)|h)
      · intro i; fin_cases i <;> constructor <;> dsimp <;> linarith
      · intro i; fin_cases i <;> constructor <;> dsimp <;> linarith
      · exact h.1
  have hn : volume (S ∩ {p | p 0 + p 1 = 1}) = 0 :=
    measure_mono_null inter_subset_right diagonal_null
  have h1 : volume (half ∪ T) = 1 := by
    rw [← hS, hu]
    refine le_antisymm (measure_mono subset_union_left) ((measure_union_le _ _).trans ?_)
    rw [hn, add_zero]
  rw [measure_union' hd half_open.measurableSet, hT] at h1
  have h2 := congrArg (fun a : ℝ≥0∞ => a * (2 : ℝ≥0∞)⁻¹) h1
  rw [← mul_two, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one,
    one_mul] at h2
  simpa [one_div, ENNReal.ofReal_inv_of_pos] using h2

private def columns (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p 0 • u + p 1 • v
  map_add' := by intros; simp only [PiLp.add_apply,add_smul]; abel
  map_smul' := by intros; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]

private lemma columns_det (u v : Plane) : LinearMap.det (columns u v) = cross u v := by
  have h0 : columns u v (EuclideanSpace.single 0 1) = u := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0) • u +
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1) • v = u
    simp
  have h1 : columns u v (EuclideanSpace.single 1 1) = v := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0) • u +
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1) • v = v
    simp
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, cross, mul_comm]

private lemma inside_eq (a b c : Plane) :
    inside a b c = (fun p => p + -a) ⁻¹' (columns (b-a) (c-a) '' half) := by
  ext p
  constructor
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    refine ⟨WithLp.toLp 2 ![s,t], ⟨hs,ht,hst⟩, ?_⟩
    change s • (b-a) + t • (c-a) = _
    simp only [add_comm a, add_neg_cancel_right]
  · rintro ⟨v,hv,he⟩
    refine ⟨v 0,v 1,hv.1,hv.2.1,hv.2.2,?_⟩
    change v 0 • (b-a) + v 1 • (c-a) = p + -a at he
    rw [he, add_comm p, add_neg_cancel_left]

lemma inside_open {a b c : Plane} (h : 0 < cross (b-a) (c-a)) : IsOpen (inside a b c) := by
  let f := columns (b-a) (c-a)
  have hf : LinearMap.det f ≠ 0 := (columns_det _ _).trans_ne h.ne'
  have hs : Function.Surjective f := (f.equivOfDetNeZero hf).surjective
  rw [inside_eq]
  exact (f.isOpenMap_of_finiteDimensional hs _ half_open).preimage (by fun_prop)

theorem volume_inside (a b c : Plane) : volume (inside a b c) = ENNReal.ofReal (area a b c) := by
  rw [inside_eq, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    columns_det, volume_half, ← ENNReal.ofReal_mul (abs_nonneg _), area, mul_one_div]

end LJ.Exp.Faces
