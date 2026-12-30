import LJExp.Euclidean.Tangent
import LJExp.Euclidean.Trace

/-! # A comparison of two centred free energies

Take a tangent to the entropy along an optimal coupling. The two
linear tilts can be different. A further deterministic linear form
can be subtracted from the derivative discrepancy before testing it.
-/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Couple Pinned Deformation

variable {d : ℕ} {K H : Vec d → ℝ} {P Q : Measure (Vec d)}
  {a b : ℝ} {J : Measure (Vec d × Vec d)}

def centered (P : Measure (Vec d)) :=
  ∀ L : Vec d →L[ℝ] ℝ, (∫ x, L x ∂P) = 0

lemma centered_marginal (hp : centered P) (hq : centered Q) (hj : Coupled P Q J)
    (h₁ : MemLp id 2 P) (h₂ : MemLp id 2 Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (L : Vec d →L[ℝ] ℝ) :
    Integrable (fun z => L (z.2-z.1)) J ∧ (∫ z, L (z.2-z.1) ∂J) = 0 := by
  have h {R : Measure (Vec d)} [IsProbabilityMeasure R] (hh : MemLp id 2 R) :
      Integrable L R := ((hh.norm.integrable (by norm_num)).const_mul ‖L‖).mono'
        L.continuous.aestronglyMeasurable (.of_forall fun x => L.le_opNorm x)
  have hfst := (fst_mp hj).integrable_comp_of_integrable (h h₁)
  have hsnd := (snd_mp hj).integrable_comp_of_integrable (h h₂)
  have he : (fun z : Vec d × Vec d => L (z.2-z.1)) =
      fun z => (L ∘ Prod.snd) z - (L ∘ Prod.fst) z := by ext; simp
  rw [he,integral_sub hsnd hfst]
  refine ⟨hsnd.sub' hfst,sub_eq_zero.mpr ?_⟩
  have he₁ := integral_map (μ := J) measurable_fst.aemeasurable L.continuous.aestronglyMeasurable
  have he₂ := integral_map (μ := J) measurable_snd.aemeasurable L.continuous.aestronglyMeasurable
  rw [hj.1,hp] at he₁
  rw [hj.2,hq] at he₂
  exact he₂.symm.trans he₁

theorem tangent_bound (hk : SmoothEnergy K) (hh : SmoothEnergy H)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : 0 < a) (hb : 0 < b)
    (ha' : P = volume.withDensity (fun x => ENNReal.ofReal (law K a x)))
    (hb' : Q = volume.withDensity (fun x => ENNReal.ofReal (law H b x)))
    (hp : centered P) (hq : centered Q)
    (L : Vec d →L[ℝ] ℝ) {Y : Vec d → ℝ} (hi : Integrable Y P)
    (hy : ∀ x y, H x + fderiv ℝ K x (y-x) + L (y-x) ≤ H y + Y x) :
    Real.log b ≤ Real.log a + (∫ x, K x-H x ∂P) + ∫ x, Y x ∂P := by
  have he := gibbs_entropy hh hb hb'
  obtain ⟨R,hr,_,h⟩ := entropy_gradient hk ha ha' he
  have sp := (gibbs_entropy hk ha ha').2.1
  have sq := he.2.1
  obtain ⟨il,zl⟩ := centered_marginal hp hq hr sp sq L
  have iw := work_integrable hk sp sq hr
  have ik : Integrable K P := integrable_energy hk sp
  have ih : Integrable H P := integrable_energy hh sp
  have ih' : Integrable H Q := integrable_energy hh sq
  have ip := (fst_mp hr).integrable_comp_of_integrable ih
  have iq := (snd_mp hr).integrable_comp_of_integrable ih'
  have iy := (fst_mp hr).integrable_comp_of_integrable hi
  have hbnd := integral_mono ((ip.fun_add iw).fun_add il) (iq.fun_add iy) (fun z => hy z.1 z.2)
  rw [integral_add (ip.fun_add iw) il,integral_add ip iw,integral_add iq iy,zl] at hbnd
  have e₁ (f : Vec d → ℝ) (hf : Integrable f P) :
      (∫ x, (f ∘ Prod.fst) x ∂R) = ∫ x, f x ∂P := by
    have hm : AEStronglyMeasurable f (R.map Prod.fst) := hr.1.symm ▸ hf.aestronglyMeasurable
    exact (integral_map measurable_fst.aemeasurable hm).symm.trans (by rw [hr.1])
  have e₂ : (∫ x, (H ∘ Prod.snd) x ∂R) = ∫ x, H x ∂Q :=
    (integral_map measurable_snd.aemeasurable
      (hh.1.continuous.aestronglyMeasurable (μ := R.map Prod.snd))).symm.trans (by rw [hr.2])
  rw [e₁ H ih,e₁ Y hi,e₂] at hbnd
  rw [integral_sub ik ih]
  linarith only [h,hbnd]

variable {I : Type} [Fintype I] {F G : (I → Plane) → ℝ} {t : ℝ}

lemma center_prob (h : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (ht : 0 < t) (hm : Moments (potential F t) a) :
    centered (prob (potential F t)) := by
  intro L
  rw [unpack_integral hm]
  have hz := ((best_min h hp ht).centered (massive_cont h _) ht (massive_ge hp _)
    (L.comp (pack I).toContinuousLinearMap)).2
  exact (congrArg (· / part (potential F t)) hz).trans (zero_div _)

lemma zero_test (h : centered P) (hp : MemLp id 2 P) [IsProbabilityMeasure P]
    (L : Vec d →L[ℝ] ℝ) : Integrable L P ∧ (∫ x, L x ∂P) = 0 :=
  ⟨((hp.norm.integrable (by norm_num)).const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable
    (.of_forall fun x => L.le_opNorm x),h L⟩

theorem compare_values (hc : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (hc' : Continuous G) (hp' : ∀ x, 0 ≤ G x) (ht : 0 < t)
    (hm : Moments (potential F t) a) (hm' : Moments (potential G t) b)
    (hk : SmoothEnergy (lift (potential F t))) (hh : SmoothEnergy (lift (potential G t)))
    (L : Vec (dim I) →L[ℝ] ℝ) {Y : Vec (dim I) → ℝ}
    (hi : Integrable Y (prob (potential F t)))
    (hy : ∀ x y, lift (potential G t) x + fderiv ℝ (lift (potential F t)) x (y-x) + L (y-x) ≤
      lift (potential G t) y + Y x) :
    value G t ≤ value F t +
      (∫ x, lift F x - lift G x ∂prob (potential F t)) + ∫ x, Y x ∂prob (potential F t) := by
  have := (gibbs hm).1
  have := (gibbs hm').1
  have h := center_prob hc hp ht hm
  have hs := gibbs_second hk (gibbs hm)
  have e := tangent_bound (P := prob (potential F t)) (Q := prob (potential G t))
    hk hh hm.pos hm'.pos rfl rfl h (center_prob hc' hp' ht hm') L hi hy
  let A := ((best F t)-(best G t)).comp (pack I).symm.toContinuousLinearMap
  obtain ⟨ia,ha⟩ := zero_test h hs A
  have eq : (fun x => lift F x-lift G x) =
      fun x => (lift (potential F t) x-lift (potential G t) x)-A x := by
    funext x
    simp only [lift,Function.comp_apply,potential,massive,A,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,sub_apply]
    ring
  rw [eq,integral_sub ((integrable_energy hk hs).sub' (integrable_energy hh hs)) ia,
    ha,sub_zero]
  exact e

end LJ.Exp.Euclidean
