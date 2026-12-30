import LJExp.Euclidean.Second

/-! # Coupling in arbitrary common site coordinates

The chart can rotate the two components separately at every matched site.
The plan is independent of the test vector. The identity for a symmetric
quadratic test follows by summing the rank-one identities.
-/

open MeasureTheory Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Couple Pinned

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

structure Chart (S I : Type) where
  index : S ↪ I
  frame : S → Plane ≃ₗᵢ[ℝ] Plane

namespace Chart
variable (e : Chart S I)

def read (x : I → Plane) (j : S) := (e.frame j).symm (x (e.index j))

def put : (S → Plane) →L[ℝ] (I → Plane) :=
  ContinuousLinearMap.pi fun i => if h : ∃ j, e.index j = i then
    (e.frame h.choose).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj h.choose) else 0

omit [Fintype I] in
lemma put_at (v : S → Plane) (j : S) : e.put v (e.index j) = e.frame j (v j) := by
  have h : ∃ k, e.index k = e.index j := ⟨j,rfl⟩
  rw [put,ContinuousLinearMap.pi_apply,dite_eq_left h,e.index.injective h.choose_spec]
  rfl

omit [Fintype I] in
lemma put_out (v : S → Plane) {i : I} (h : i ∉ Set.range e.index) : e.put v i = 0 := by
  change ¬∃ j, e.index j = i at h
  rw [put,ContinuousLinearMap.pi_apply,dite_eq_right h]; rfl

lemma put_inner (v : S → Plane) (x : I → Plane) :
    ⟪pack I (e.put v),pack I x⟫ = ∑ j, ⟪v j,e.read x j⟫ := by
  rw [pack_inner]
  symm
  refine Fintype.sum_of_injective e.index e.index.injective _ _ ?_ ?_
  · intro i hi; rw [e.put_out v hi,inner_zero_left]
  intro j
  rw [e.put_at,read,← (e.frame j).inner_map_map (v j) ((e.frame j).symm _),
    LinearIsometryEquiv.apply_symm_apply]

def embed : Vec (dim S) →ₗᵢ[ℝ] Vec (dim I) where
  toLinearMap := (pack I).toLinearMap.comp (e.put.toLinearMap.comp (pack S).symm.toLinearMap)
  norm_map' x := by
    let v := (pack S).symm x
    change ‖pack I (e.put v)‖ = ‖x‖
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq,e.put_inner]
    simp only [read,put_at,LinearIsometryEquiv.symm_apply_apply,real_inner_self_eq_norm_sq]
    exact unpack_sq x

lemma embed_apply (v : S → Plane) : e.embed (pack S v) = pack I (e.put v) := by
  change pack I (e.put ((pack S).symm (pack S v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

end Chart

variable {K : (I → Plane) → ℝ} {H : (J → Plane) → ℝ} {a b : ℝ}

def test (e : Chart S I) (f : Chart S J) (K : (I → Plane) → ℝ) (H : (J → Plane) → ℝ)
    (v : S → Plane) (z : Vec (dim I) × Vec (dim J)) :=
  let x := (pack I).symm z.1
  let y := (pack J).symm z.2
  (∑ j, ⟪v j,e.read x j-f.read y j⟫) * (fderiv ℝ K x (e.put v)-fderiv ℝ H y (f.put v))

lemma deriv_unpack (hk : ContDiff ℝ 2 K) (x v : I → Plane) :
    fderiv ℝ (lift K) (pack I x) (pack I v) = fderiv ℝ K x v := by
  rw [lift,fderiv_comp _ (hk.differentiable (by norm_num) _) (pack I).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply]
  simp

lemma test_eq (e : Chart S I) (f : Chart S J)
    (hk : ContDiff ℝ 2 K) (hh : ContDiff ℝ 2 H) (v : S → Plane) :
    test e f K H v = obs (lift K) (lift H) e.embed f.embed (pack S v) (pack S v) := by
  funext ⟨x,y⟩
  obtain ⟨x,rfl⟩ := (pack I).surjective x
  obtain ⟨y,rfl⟩ := (pack J).surjective y
  simp only [test,obs,delta,Chart.embed_apply,Chart.put_inner,inner_sub_right,
    sum_sub_distrib,ContinuousLinearEquiv.symm_apply_apply,deriv_unpack hk,deriv_unpack hh]

theorem chart_coupling (e : Chart S I) (f : Chart S J)
    (hk : SmoothEnergy (lift K)) (hh : SmoothEnergy (lift H))
    (hp : Moments K a) (hq : Moments H b) :
    ∃ μ, Coupled (prob K) (prob H) μ ∧ IsProbabilityMeasure μ ∧
      ∀ v, Integrable (test e f K H v) μ ∧ (∫ z, test e f K H v z ∂μ) = 0 := by
  have sm {T : Type} [Fintype T] {F : (T → Plane) → ℝ} (h : SmoothEnergy (lift F)) :
      ContDiff ℝ 2 F := by
    simpa only [lift,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      h.1.comp (pack T).contDiff
  have p := gibbs hp
  have q := gibbs hq
  have := p.1
  obtain ⟨μ,hμ,he⟩ := stationary e.embed f.embed hk hh p q
  refine ⟨μ,hμ,prob_of_coupled hμ,fun v => ?_⟩
  rw [test_eq e f (sm hk) (sm hh)]
  exact ⟨(controlled_obs _ _ hk hh p q _ _).integrable hμ,he _⟩

theorem variance (hk : SmoothEnergy (lift K)) (hp : Moments K a)
    (f : Vec (dim I) → ℝ) (hf : ContDiff ℝ 1 f) (hi : MemLp f 2 (prob K))
    (g : Vec (dim I) → ℝ) (hg : Integrable g (prob K))
    (hd : ∀ x v, (fderiv ℝ f x v)^2 ≤ g x * Hess (lift K) x v) (pg : ∀ x, 0 ≤ g x) :
    (∫ x, (f x - ∫ y, f y ∂prob K)^2 ∂prob K) ≤ ∫ x, g x ∂prob K :=
  variance_bound hk (gibbs hp) hf hi hg hd pg

end LJ.Exp.Euclidean
