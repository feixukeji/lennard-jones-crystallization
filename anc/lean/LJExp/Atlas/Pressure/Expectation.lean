import LJExp.Atlas.Pressure.Dual

/-! # Linear observations in the two centred marginals -/

open MeasureTheory Filter Finset
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean Pinned

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type} [Fintype I] [Fintype J]
  {K : (I → Plane) → ℝ} {t C D : ℝ}

lemma mean_sum {S : Type} (s : Finset S) {f : S → Ω → ℝ} {b : S → ℝ}
    (h : ∀ i ∈ s, Mean μ (f i) (b i)) :
    Mean μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  refine ⟨integrable_finsetSum s (fun i hi => (h i hi).int),?_⟩
  rw [integral_finsetSum s (fun i hi => (h i hi).int)]
  exact sum_le_sum fun i hi => (h i hi).le

lemma mean_le {f g : Ω → ℝ} {a : ℝ} (hg : Mean μ g a) (hm : AEStronglyMeasurable f μ)
    (hn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : Mean μ f a := by
  have hf := hg.int.mono_nonneg hm (ae_of_all _ hn) (ae_of_all _ h)
  exact ⟨hf,(integral_mono hf hg.int h).trans hg.le⟩

lemma mean_diff {f g : Ω → Plane} {a b : ℝ} (hf : Mean μ (fun x => ‖f x‖^2) a)
    (hg : Mean μ (fun x => ‖g x‖^2) b) (hm : Measurable f) (hm' : Measurable g) :
    Mean μ (fun x => ‖f x-g x‖^2) (2*(a+b)) :=
  mean_le ((hf.add hg).mul (by norm_num)) (by fun_prop) (fun _ => sq_nonneg _)
    (fun _ => norm_sq_sub_le _ _)

def sample (π : Ω → Vec (dim I)) (x : Ω) := (pack I).symm (π x)

lemma sample_meas {π : Ω → Vec (dim I)} (hm : Measurable π) :
    Measurable (sample (I := I) π) := (pack I).symm.continuous.measurable.comp hm

lemma sample_integral (h : Moments K C) {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob K)) (g : (I → Plane) → ℝ) (hg : Measurable g) :
    (∫ x, g (sample π x) ∂μ) = (∫ x, g x ∂Pinned.density K) / part K := by
  let f := g ∘ (pack I).symm
  have hf : Measurable f := hg.comp (pack I).symm.continuous.measurable
  have he : (∫ x, f (π x) ∂μ) = ∫ x, f x ∂prob K := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [unpack_integral h] at he
  simpa only [f,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using! he

lemma sample_integrable (h : Moments K C) {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob K)) {g : (I → Plane) → ℝ}
    (hi : Integrable g (Pinned.density K)) : Integrable (fun x => g (sample π x)) μ := by
  let f := g ∘ (pack I).symm
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-K x))) :=
    h.cont.neg.rexp.measurable.ennreal_ofReal
  have hm' : Measurable (fun x => ENNReal.ofReal (Real.exp (-Euclidean.lift K x)/part K)) :=
    (h.cont.comp (pack I).symm.continuous).neg.rexp.measurable.div_const _ |>.ennreal_ofReal
  have hh : Integrable f (prob K) := by
    rw [Pinned.density,integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    rw [prob,integrable_withDensity_iff_integrable_smul' hm'
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← (pack_volume I).integrable_comp_emb (pack_emb I)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at hi
    simpa only [f,Function.comp_def,Euclidean.lift,ContinuousLinearEquiv.symm_apply_apply,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le h.pos.le),smul_eq_mul,
      div_mul_eq_mul_div] using! hi.div_const (part K)
  exact hp.integrable_comp_of_integrable hh

lemma sample_centered {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob (potential K t))) (ht : 0 < t)
    (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (h : Moments (potential K t) C)
    (B : (I → Plane) →L[ℝ] ℝ) :
    Integrable (fun x => B (sample π x)) μ ∧ (∫ x, B (sample π x) ∂μ) = 0 := by
  have hh := (best_min hc hk ht).centered (massive_cont hc t) ht (massive_ge hk t) B
  refine ⟨sample_integrable h hp hh.1,?_⟩
  rw [sample_integral h hp B B.continuous.measurable]
  exact (congrArg (· / part (potential K t)) hh.2).trans (zero_div _)

lemma sample_bound {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob (potential K t))) (ht : 0 < t)
    (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (h : Moments (potential K t) C)
    (A : (I → Plane) →L[ℝ] Plane) (hD : 0 < D)
    (ha : ∀ x y, ‖A y‖^2 ≤ D * (K (x+y)+K (x-y)-2*K x + 2*t*squares y)) :
    Mean μ (fun x => ‖A (sample π x)‖^2) (128 * Real.exp 1 ^ 2 * D) := by
  have he (x y) : ‖A (x-y)‖^2 ≤ 4*D * (massive K t x + massive K t y -
      2*massive K t ((2:ℝ)⁻¹ • (x+y))) := by
    have hh := ha ((2:ℝ)⁻¹ • (x+y)) ((2:ℝ)⁻¹ • (x-y))
    rw [← massive_second, show (2:ℝ)⁻¹ • (x+y) + (2:ℝ)⁻¹ • (x-y) = x by module,
      show (2:ℝ)⁻¹ • (x+y) - (2:ℝ)⁻¹ • (x-y) = y by module,
      map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)] at hh
    linarith only [hh]
  have hb := (best_min hc hk ht).observation (massive_cont hc t) ht (massive_ge hk t)
    (by positivity : 0 < 4*D) A he
  refine ⟨sample_integrable h hp hb.int,?_⟩
  rw [sample_integral h hp (fun x => ‖A x‖^2) (by fun_prop),div_le_iff₀ h.pos]
  exact hb.le.trans_eq (by change 32*Real.exp 1^2*(4*D)*part (potential K t) = _; ring)

lemma sample_mass {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob (potential K t))) (ht : 0 < t)
    (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (h : Moments (potential K t) C)
    (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x)
    (A : (I → Plane) →L[ℝ] Plane) (hD : 0 < D)
    (ha : ∀ y, ‖A y‖^2 ≤ D*squares y) :
    Mean μ (fun x => ‖A (sample π x)‖^2) (128 * Real.exp 1 ^ 2 * (D/(2*t))) := by
  refine sample_bound hp ht hc hk h A (by positivity) (fun x y => (ha y).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hD.le (hs x y)]

end LJ.Exp.Atlas.Pressure
