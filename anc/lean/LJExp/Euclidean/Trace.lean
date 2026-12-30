import LJExp.Euclidean.Chart

/-! # Mass interpolation by supporting lines

The variable is half the squared mass. On a compact subinterval of the
positive half-line, the trace is decreasing. Equalities for the integral
of the trace follow from the supporting lines by subdivision; differentiating
the minimiser with respect to the mass is unnecessary.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Pinned Deformation
open Vibration (Mean)

def supports (F T : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → F x - F y ≤ (y-x)*T x

namespace supports
variable {F T : ℝ → ℝ} {s t : ℝ}

lemma anti (h : supports F T) : AntitoneOn T (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
  linarith only [h x hx y hy,h y hy x hx]

lemma integrable (h : supports F T) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable T volume s t :=
  (h.anti.mono (show uIcc s t ⊆ Ioi 0 from fun _ hx =>
    (lt_min hs ht).trans_le hx.1)).intervalIntegrable

private lemma sandwich (h : supports F T) (hs : 0 < s) (hle : s ≤ t) :
    (t-s)*T t ≤ ∫ x in s..t, T x ∧ (∫ x in s..t, T x) ≤ (t-s)*T s := by
  have ht := hs.trans_le hle
  have hi := h.integrable hs ht
  have hl : (∫ _ in s..t, T t) ≤ ∫ x in s..t, T x :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
      (fun _ hx => h.anti (hs.trans_le hx.1) ht hx.2)
  have hu : (∫ x in s..t, T x) ≤ ∫ _ in s..t, T s :=
    intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
      (fun _ hx => h.anti hs (hs.trans_le hx.1) hx.1)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro hl hu

private lemma subdivide (h : supports F T) (k : ℕ) (hs : 0 < s) (hle : s ≤ t) :
    |F s - F t - ∫ x in s..t, T x| ≤ (1/2:ℝ)^k * ((t-s)*(T s-T t)) := by
  have ht := hs.trans_le hle
  induction k generalizing s t with
  | zero =>
    obtain ⟨a,b⟩ := h.sandwich hs hle
    rw [abs_le,pow_zero]
    constructor <;> linarith only [a,b,h s hs t ht,h t ht s hs]
  | succ k ih =>
    let r := (s+t)/2
    have hr : s ≤ r := by unfold r; linarith
    have hr' : r ≤ t := by unfold r; linarith
    have hp := hs.trans_le hr
    have e := intervalIntegral.integral_add_adjacent_intervals (h.integrable hs hp)
      (h.integrable hp ht)
    obtain ⟨a,b⟩ := abs_le.mp (ih hs hr hp)
    obtain ⟨c,d⟩ := abs_le.mp (ih hp hr' ht)
    rw [abs_le,pow_succ]
    unfold r at a b c d e
    constructor <;> linarith only [a,b,c,d,e]

theorem identity (h : supports F T) (hs : 0 < s) (hle : s ≤ t) :
    F s - F t = ∫ x in s..t, T x := by
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ((t-s)*(T s-T t))
  rw [zero_mul] at h₀
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto h₀ (.of_forall fun k => h.subdivide k hs hle)))

end supports

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ} {s t : ℝ}

def squares (x : I → Plane) := ∑ i, ‖x i‖^2

def massive (K : (I → Plane) → ℝ) (t : ℝ) (x : I → Plane) := K x+t*squares x

def best (K : (I → Plane) → ℝ) (t : ℝ) :=
  if minimum (massive K t) 0 then 0 else
    if h : ∃ B, minimum (massive K t) B then h.choose else 0

def potential (K : (I → Plane) → ℝ) (t : ℝ) (x : I → Plane) :=
  massive K t x + best K t x

def value (K : (I → Plane) → ℝ) (t : ℝ) := Real.log (part (potential K t))

def trace (K : (I → Plane) → ℝ) (t : ℝ) :=
  (∫ x, squares x ∂Pinned.density (potential K t)) / part (potential K t)

lemma squares_nn (x : I → Plane) : 0 ≤ squares x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma squares_cont : Continuous (squares (I := I)) := by unfold squares; fun_prop

lemma massive_cont (hk : Continuous K) (t : ℝ) : Continuous (massive K t) :=
  hk.add (squares_cont.const_mul t)

lemma massive_ge (hk : ∀ x, 0 ≤ K x) (t : ℝ) (x : I → Plane) :
    t*(∑ i, ‖x i‖^2) ≤ massive K t x := le_add_of_nonneg_left (hk _)

lemma best_min (hc : Continuous K) (hk : ∀ x, 0 ≤ K x) (ht : 0 < t) :
    minimum (massive K t) (best K t) := by
  have h := minimum_exists (massive_cont hc t) ht (massive_ge hk t)
  rw [best,dite_eq_left h]
  split
  · assumption
  exact h.choose_spec

lemma squares_second (x y : I → Plane) :
    squares (x+y) + squares (x-y) - 2*squares x = 2*squares y := by
  unfold squares
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.add_apply, Pi.sub_apply]
    linarith [parallelogram_law_with_norm ℝ (x i) (y i)]

lemma massive_second (K : (I → Plane) → ℝ) (t : ℝ) (x y : I → Plane) :
    massive K t (x+y) + massive K t (x-y) - 2*massive K t x =
      K (x+y)+K (x-y)-2*K x + 2*t*squares y := by
  unfold massive
  linear_combination t * squares_second x y

lemma potential_moments (hc : Continuous K) (hk : ∀ x, 0 ≤ K x)
    (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x) (ht : 0 < t) :
    Moments (potential K t) (32*Real.exp 1^2*(2/t)) := by
  apply (best_min hc hk ht).moments (massive_cont hc t) ht (massive_ge hk t) (by positivity)
  intro i x y
  let z := (2:ℝ)⁻¹ • (x+y)
  let w := (2:ℝ)⁻¹ • (x-y)
  have e₁ : z+w = x := by unfold z w; module
  have e₂ : z-w = y := by unfold z w; module
  have e := massive_second K t z w
  rw [e₁,e₂] at e
  have e' := hs z w
  rw [e₁,e₂] at e'
  have h₁ : ‖w i‖^2 ≤ squares w := Finset.single_le_sum (f := fun j => ‖w j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₂ : (x-y) i = (2:ℝ) • w i := by
    unfold w
    rw [Pi.smul_apply,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [h₂,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_pow,div_mul_eq_mul_div,
    le_div_iff₀ ht]
  change _ ≤ 2*(massive K t x + massive K t y - 2*massive K t z)
  linarith only [e,e',mul_le_mul_of_nonneg_left h₁ ht.le]

theorem value_supports (hc : Continuous K) (hk : ∀ x, 0 ≤ K x)
    (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x) : supports (value K) (trace K) := by
  intro s hs' t ht
  have hm := potential_moments hc hk hs hs'
  have hmt := potential_moments hc hk hs ht
  have h₁ : Integrable squares (Pinned.density (potential K s)) :=
    (Vibration.Mean.sum Finset.univ hm.site).int
  have h₂ : Mean (Pinned.density (potential K s)) (fun x => (t-s)*squares x)
      ((t-s)*trace K s*part (potential K s)) := by
    refine ⟨h₁.const_mul _,le_of_eq ?_⟩
    rw [integral_const_mul,mul_assoc,trace,div_mul_cancel₀ _ hm.pos.ne']
  have q := (best_min hc hk hs').compare (massive_cont hc s) hs' (massive_ge hk s) hm
    h₂ (massive K t) (fun x => le_of_eq (by unfold massive; ring)) (best K t)
  change (∫⁻ x, ee (-potential K s x)) ≤ ee _ * ∫⁻ x, ee (-potential K t x) at q
  rw [hm.integral,hmt.integral,ee,ee,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add] at q
  exact sub_le_iff_le_add.mpr (ee_le q)

theorem value_integral (hc : Continuous K) (hk : ∀ x, 0 ≤ K x)
    (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x) (hs' : 0 < s) (hle : s ≤ t) :
    value K s - value K t = ∫ u in s..t, trace K u :=
  (value_supports hc hk hs).identity hs' hle

end LJ.Exp.Euclidean
