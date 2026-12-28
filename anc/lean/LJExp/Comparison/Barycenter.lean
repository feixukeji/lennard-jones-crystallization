import LJExp.Comparison.Center
import LJExp.Labels.Persist

/-! # The barycentre of a labelled class

Boundedness of the set of free coordinates suffices for all the first
moments. A relative diameter bound on the set of configurations passes
to its barycentre. This both prevents collisions there and justifies
using the unmodified energy in the change of variables.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ

variable {I : Type} [Fintype I] {N : ℕ} {m n κ β U ε : ℝ} {χ : ℝ → ℝ}
    {A : Set (I → Plane)} {g : (I → Plane) → ℝ}

def meanPoint (A : Set (I → Plane)) (g : (I → Plane) → ℝ) :=
  (∫ x in A, g x)⁻¹ • ∫ x in A, g x • x

lemma meanPoint_centered (h : IntegrableOn g A) (hi : IntegrableOn (fun x => g x • x) A)
    (hp : 0 < ∫ x in A, g x) :
    IntegrableOn (fun x => g x • (x - meanPoint A g)) A ∧
    ∫ x in A, g x • (x - meanPoint A g) = 0 := by
  simp only [smul_sub]
  refine ⟨hi.sub (h.smul_const _), ?_⟩
  rw [integral_sub hi (h.smul_const _), integral_smul_const, meanPoint, smul_inv_smul₀ hp.ne',
    sub_self]

lemma first_moment (hA : MeasurableSet A) (hB : Bornology.IsBounded A)
    (hg : IntegrableOn g A) :
    IntegrableOn (fun x => g x • x) A := by
  obtain ⟨D,hD⟩ := hB.exists_norm_le
  refine (hg.norm.mul_const D).mono' (hg.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg _)

lemma positive_class (hn : 2 < n) (hm : n < m) (hb : 0 < β) (U : ℝ)
    (hB : Bornology.IsBounded A) (ha : volume A ≠ 0)
    {X : (I → Plane) → Fin N → Plane} (hX : Measurable X) :
    let f := fun x => Real.exp (U - β * Gen.energy m n (X x))
    IntegrableOn f A ∧ 0 < ∫ x in A, f x := by
  intro f
  have hm' : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm (N := N))]
    exact Low.measurable_HF _ _
  have hf : Measurable f :=
    (measurable_const.sub ((hm'.comp hX).const_mul β)).exp
  obtain ⟨K,hK⟩ := Low.energy_lb hn hm N
  have hi : IntegrableOn f A := by
    have hc : IntegrableOn (fun _ : I → Plane => Real.exp (U + β * K)) A :=
      integrableOn_const hB.measure_lt_top.ne
    refine hc.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hK (X x)) hb.le])
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr ?_⟩
  have he : Function.support f = univ := by ext x; simp [f, Function.support, Real.exp_ne_zero]
  rw [he, Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr ha

private lemma mean_linear (hA : MeasurableSet A) (hB : Bornology.IsBounded A)
    (hg : IntegrableOn g A) (hn : ∀ x ∈ A, 0 ≤ g x)
    (hp : 0 < ∫ x in A, g x) {r : ℝ} (L : (I → Plane) →L[ℝ] Plane)
    (x : I → Plane) (h : ∀ z ∈ A, ‖L (z-x)‖ ≤ r) :
    ‖L (meanPoint A g - x)‖ ≤ r := by
  have hi := first_moment hA hB hg
  have hj : IntegrableOn (fun z => g z • (z-x)) A := by
    simp only [smul_sub]; exact hi.sub (hg.smul_const x)
  have he : ∫ z in A, g z • (z-x) = (∫ z in A, g z) • (meanPoint A g - x) := by
    simp only [smul_sub]
    rw [integral_sub hi (hg.smul_const _), integral_smul_const, meanPoint, smul_inv_smul₀ hp.ne']
  have hu : ‖∫ z in A, L (g z • (z-x))‖ ≤ ∫ z in A, g z * r := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (L.integrable_comp hj).norm (hg.mul_const _) ?_)
    filter_upwards [ae_restrict_mem hA] with z hz
    rw [map_smul, norm_smul, Real.norm_of_nonneg (hn z hz)]
    exact mul_le_mul_of_nonneg_left (h z hz) (hn z hz)
  rw [L.integral_comp_comm hj, he, map_smul, norm_smul, Real.norm_of_nonneg hp.le,
    integral_mul_const] at hu
  exact le_of_mul_le_mul_left hu hp

lemma affine_relative (hA : MeasurableSet A) (hB : Bornology.IsBounded A)
    (hg : IntegrableOn g A) (hn : ∀ x ∈ A, 0 ≤ g x) (hp : 0 < ∫ x in A, g x)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) (b : Fin N → Plane)
    (h : ∀ x ∈ A, ∀ z ∈ A, Labels.Relative ε (b + T x) (b + T z)) :
    ∀ x ∈ A, Labels.Relative ε (b + T x) (b + T (meanPoint A g)) := by
  intro x hx i j
  let L := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) j) -
    ContinuousLinearMap.proj i).comp T
  have he (z : I → Plane) : L (z-x) =
      ((b + T z) j - (b + T x) j) - ((b + T z) i - (b + T x) i) := by
    change T (z-x) j - T (z-x) i = _
    simp only [map_sub, Pi.add_apply, Pi.sub_apply]; abel
  rw [← he]
  exact mean_linear hA hB hg hn hp L x fun z hz => (he z).symm ▸ h x hx z hz i j

theorem class_integral (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hk : 0 < κ)
    (hb : 0 < β) (U : ℝ) (he : 0 ≤ ε) (he' : ε < 1) (hek : ε / (1-ε) ≤ κ)
    (hA : MeasurableSet A) (hB : Bornology.IsBounded A) (ha : volume A ≠ 0)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) (b : Fin N → Plane)
    (hi : ∀ x ∈ A, Function.Injective (b + T x))
    (h : ∀ x ∈ A, ∀ z ∈ A, Labels.Relative ε (b + T x) (b + T z))
    (B : (I → Plane) →L[ℝ] ℝ) :
    let f := fun x => Real.exp (U - β * Gen.energy m n (b + T x))
    let Y := b + T (meanPoint A f)
    Function.Injective Y ∧
    (∫⁻ x in A, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (Real.exp (U - β * Gen.energy m n Y - Fintype.card I * Real.log β)) *
        ∫⁻ v, ENNReal.ofReal (Real.exp (-(vibrationEnergy m n χ κ β Y (T v) + B v))) := by
  intro f Y
  obtain ⟨hg,hp⟩ := positive_class hn hm hb U hB ha
    (show Measurable fun x => b + T x from measurable_const.add T.continuous.measurable)
  have hn' : ∀ x ∈ A, 0 ≤ f x := fun _ _ => (Real.exp_pos _).le
  have hrel := affine_relative hA hB hg hn' hp T b h
  have hinj : Function.Injective Y := by
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero ha
    intro i j hij
    by_contra hne
    have hl := (hrel x hx).lower j i
    change _ ≤ ‖Y i - Y j‖ at hl
    rw [hij, sub_self, norm_zero] at hl
    exact (mul_pos (sub_pos.mpr he') (norm_sub_pos_iff.mpr ((hi x hx).ne hne))).not_ge hl
  obtain ⟨hj,hz⟩ := meanPoint_centered hg (first_moment hA hB hg) hp
  have eq (x) : Y + T (x - meanPoint A f) = b + T x := by
    unfold Y; rw [map_sub]; abel
  refine ⟨hinj, class_bound T hχ hk hb hA hg hn' hj hz hinj ?_ ?_ B⟩
  · intro x hx i j
    have h₁ : Labels.Relative (ε/(1-ε)) Y (b + T x) := (hrel x hx).reverse he he'
    rw [← eq] at h₁
    have h₂ := h₁ j i
    simp only [Pi.add_apply, add_sub_cancel_left] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hek (norm_nonneg _))
  · intro x _
    rw [eq]

end LJ.Exp.Comparison
