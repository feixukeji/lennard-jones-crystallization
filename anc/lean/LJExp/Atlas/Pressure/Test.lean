import LJExp.Atlas.Pressure.Expectation
import LJExp.Atlas.Pressure.Match

/-! # A single coupling for all weighted, centred tests on a chart -/

open MeasureTheory Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ LJ.Exp.Euclidean Deformation

abbrev Pair (I J : Type) [Fintype I] [Fintype J] := Vec (dim I) × Vec (dim J)

def ZeroMean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = 0

namespace ZeroMean
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

lemma sub (h : ZeroMean μ f) (k : ZeroMean μ g) : ZeroMean μ (fun x => f x-g x) :=
  ⟨h.1.sub' k.1,by rw [integral_sub h.1 k.1,h.2,k.2,sub_zero]⟩

lemma mul (h : ZeroMean μ f) (r : ℝ) : ZeroMean μ (fun x => r*f x) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_zero]⟩

lemma sum {S : Type} [Fintype S] {F : S → Ω → ℝ} (h : ∀ i, ZeroMean μ (F i)) :
    ZeroMean μ (fun x => ∑ i, F i x) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1,by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact sum_eq_zero fun i _ => (h i).2⟩

end ZeroMean

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {K : (I → Plane) → ℝ} {H : (J → Plane) → ℝ} {t a b : ℝ}

def left (z : Pair I J) := (pack I).symm z.1
def right (z : Pair I J) := (pack J).symm z.2
def delta (e : Chart S I) (f : Chart S J) (z : Pair I J) (i : S) :=
  e.read (left z) i - f.read (right z) i

def rank (v w : S → Plane) := (∑ i, ⟪v i,w i⟫) • v
def weighted (p : S → ℝ) (x : S → Plane) := ∑ i, p i • x i
def probe (p : S → ℝ) (b : ℝ) (x : S → Plane) (i : S) :=
  p i • (x i - b • weighted p x)

def direction (a : Fin 2) : Plane := EuclideanSpace.single a 1
def along (p : S → ℝ) (a : Fin 2) (i : S) := p i • direction a
def spike (i : S) (a : Fin 2) (j : S) := if j = i then direction a else 0

lemma direction_inner (a : Fin 2) (x : Plane) : ⟪direction a,x⟫ = x a := by
  simp [direction,EuclideanSpace.inner_single_left]

lemma direction_sum (x : Plane) : ∑ a, ⟪direction a,x⟫ • direction a = x := by
  simp only [direction_inner]
  ext i
  fin_cases i <;> simp [direction]

lemma along_rank (p : S → ℝ) (w : S → Plane) (i : S) :
    ∑ a, rank (along p a) w i = p i • weighted p w := by
  have h (a) : ∑ j, ⟪along p a j,w j⟫ = ⟪direction a,weighted p w⟫ := by
    simp only [along,weighted,inner_sum,real_inner_smul_left,real_inner_smul_right]
  simp only [rank,h,Pi.smul_apply]
  simp only [along,smul_comm _ (p i),← smul_sum,direction_sum]

lemma spike_rank (p : S → ℝ) (w : S → Plane) (i : S) :
    ∑ j, ∑ a, (p j • rank (spike j a) w) i = p i • w i := by
  rw [sum_eq_single i]
  · simp only [Pi.smul_apply,← smul_sum]
    congr 1
    refine Eq.trans ?_ (direction_sum _)
    refine sum_congr rfl fun a _ => ?_
    have h (j) : ⟪spike i a j,w j⟫ = if j = i then ⟪direction a,w j⟫ else 0 := by
      by_cases hj : j = i <;> simp [spike,hj]
    simp only [rank,h,Pi.smul_apply,sum_ite_eq',mem_univ,ite_true]
    simp [spike]
  · intro j _ h; simp [rank,spike,Ne.symm h]
  · simp

lemma probe_decomp (p : S → ℝ) (b : ℝ) (w : S → Plane) :
    probe p b w =
      (∑ i, ∑ a, p i • rank (spike i a) w) - b • ∑ a, rank (along p a) w := by
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,along_rank,probe,smul_sub]
  rw [show (∑ j, ∑ a, p j • rank (spike j a) w i) = p i • w i from spike_rank p w i]
  rw [smul_comm b]

def drive (e : Chart S I) (f : Chart S J) (K : (I → Plane) → ℝ)
    (H : (J → Plane) → ℝ) (z : Pair I J) : (S → Plane) →L[ℝ] ℝ :=
  (fderiv ℝ K (left z)).comp e.put - (fderiv ℝ H (right z)).comp f.put

lemma probe_zero {μ : Measure (Pair I J)} {e : Chart S I} {f : Chart S J}
    (h : ∀ v, ZeroMean μ (test e f K H v)) (p : S → ℝ) (b : ℝ) :
    ZeroMean μ (fun z => drive e f K H z (probe p b (delta e f z))) := by
  have h₁ (v : S → Plane) :
      ZeroMean μ (fun z => drive e f K H z (rank v (delta e f z))) := by
    simp only [rank,map_smul,smul_eq_mul]
    exact h v
  have h₂ := ZeroMean.sum fun i => ZeroMean.sum fun a => (h₁ (spike i a)).mul (p i)
  have h₃ := (ZeroMean.sum fun a => h₁ (along p a)).mul b
  simp only [probe_decomp,map_sub,map_sum,map_smul,smul_eq_mul]
  exact h₂.sub h₃

lemma mass_deriv (hk : ContDiff ℝ 2 K) (t : ℝ) (x v : I → Plane) :
    fderiv ℝ (potential K t) x v =
      fderiv ℝ K x v + 2*t * ⟪pack I v, pack I x⟫ + best K t v := by
  have h : potential K t = fun y => K y + t*‖pack I y‖^2 + best K t y := by
    funext y; rw [potential,massive,pack_sq]; rfl
  have hd := ((((hk.differentiable (by norm_num) x).hasFDerivAt).add
    (((pack I).differentiableAt.hasFDerivAt.norm_sq).const_mul t)).add
      (best K t).hasFDerivAt)
  rw [h,show (fun y => K y + t*‖pack I y‖^2 + best K t y) =
    ((K + (fun y => t*‖pack I y‖^2)) + ⇑(best K t)) from rfl,hd.fderiv]
  simp [real_inner_comm,mul_assoc,mul_left_comm,ContinuousLinearEquiv.fderiv]

def diffChart (e : Chart S I) : (I → Plane) →L[ℝ] (S → Plane) :=
  ContinuousLinearMap.pi fun i => (e.frame i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (e.index i))

def probeMap (p : S → ℝ) (b : ℝ) : (S → Plane) →L[ℝ] (S → Plane) :=
  let A := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Plane) i
  ContinuousLinearMap.pi fun i => p i • (A i - b • ∑ j, p j • A j)

lemma probeMap_apply (p : S → ℝ) (b : ℝ) (w : S → Plane) :
    probeMap p b w = probe p b w := by
  ext i : 1
  simp only [probeMap,ContinuousLinearMap.pi_apply,smul_apply,sub_apply,_root_.sum_apply,
    ContinuousLinearMap.proj_apply,probe,weighted]

def score (e : Chart S I) (f : Chart S J) (K : (I → Plane) → ℝ) (H : (J → Plane) → ℝ)
    (t : ℝ) (p : S → ℝ) (b : ℝ) (z : Pair I J) :=
  let W := delta e f z
  let D := probe p b W
  drive e f K H z D + 2*t * ∑ i, ⟪D i,W i⟫

theorem sync (e : Chart S I) (f : Chart S J) (ht : 0 < t)
    (hk : ContDiff ℝ 2 K) (hh : ContDiff ℝ 2 H) (nk : ∀ x, 0 ≤ K x) (nh : ∀ x, 0 ≤ H x)
    (sk : SmoothEnergy (Euclidean.lift (potential K t)))
    (sh : SmoothEnergy (Euclidean.lift (potential H t)))
    (pk : Pinned.Moments (potential K t) a) (ph : Pinned.Moments (potential H t) b) :
    ∃ μ, Coupled (prob (potential K t)) (prob (potential H t)) μ ∧ IsProbabilityMeasure μ ∧
      ∀ p b, ZeroMean μ (score e f K H t p b) := by
  obtain ⟨μ,hμ,hprob,h⟩ := chart_coupling e f sk sh pk ph
  refine ⟨μ,hμ,hprob,fun p r => ?_⟩
  let A := (best K t).comp e.put - (best H t).comp f.put
  let B := A.comp (probeMap p r)
  have h₁ : ZeroMean μ (fun z => B (diffChart e (left z))) :=
    sample_centered (Couple.fst_mp hμ) ht hk.continuous nk pk (B.comp (diffChart e))
  have h₂ : ZeroMean μ (fun z => B (diffChart f (right z))) :=
    sample_centered (Couple.snd_mp hμ) ht hh.continuous nh ph (B.comp (diffChart f))
  have h₃ : ZeroMean μ (fun z => A (probe p r (delta e f z))) := by
    have h' := h₁.sub h₂
    simp only [← map_sub] at h'
    change ZeroMean μ (fun z => B (delta e f z)) at h'
    simpa only [B,ContinuousLinearMap.comp_apply,probeMap_apply] using h'
  have h₄ := (probe_zero (e := e) (f := f) (K := potential K t) (H := potential H t) h p r).sub h₃
  refine Eq.mp (congrArg (ZeroMean μ) (funext fun z => ?_)) h₄
  simp only [drive,A,ContinuousLinearMap.comp_apply,sub_apply,mass_deriv hk,mass_deriv hh,
    Chart.put_inner,score,delta,inner_sub_right,sum_sub_distrib]
  ring

end LJ.Exp.Atlas.Pressure
