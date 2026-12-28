import LJExp.Comparison.Temperature

/-! # Separating the low-energy part of the rewarded square

The high-energy part costs at most `exp(-L²)` times the free integral
in the eroded square, with the same Poisson prefactor. The estimate
holds for all sides `L ≥ 4` and for every sufficiently small reward.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n μ₁ μ₂ R ε θ t β L U : ℝ}

def baseWeight (m n β μ : ℝ) (N : ℕ) (x : Fin N → Plane) :=
  ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x - μ * N)))

lemma measurable_base (hn : 2 < n) (hm : n < m) (β μ : ℝ) (N : ℕ) :
    Measurable (baseWeight m n β μ N) := by
  have h : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (HF_energy hn hm (N := N))]
    exact measurable_HF m n
  exact (Real.measurable_exp.comp ((h.sub_const _).const_mul _)).ennreal_ofReal

private lemma add_base (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) (hL : 0 ≤ L)
    {G F : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞}
    (h : ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ squareBox L) →
      G N x ≤ F N x + ENNReal.ofReal (Real.exp U) * baseWeight m n β μ N x) :
    poissonInt (Local.square 0 L) G ≤ poissonInt (Local.square 0 L) F +
      ENNReal.ofReal (Real.exp (U + lX m n β μ L - L^2)) := by
  let B := fun N x => ENNReal.ofReal (Real.exp U) * baseWeight m n β μ N x
  let Λ := Local.square 0 L
  have hB (N) : Measurable (B N) := (measurable_base hn hm β μ N).const_mul _
  have he : poissonInt Λ (fun N x => F N x + B N x) =
      poissonInt Λ F + poissonInt Λ B := by
    unfold poissonInt
    rw [← mul_add, ← ENNReal.tsum_add]
    congr 1
    exact tsum_congr fun N => by rw [lintegral_add_right _ (hB N), mul_add]
  have h₁ : poissonInt Λ G ≤ poissonInt Λ (fun N x => F N x + B N x) := by
    refine poissonInt_mono_ae (measurableSet_square 0 L) fun N => ?_
    filter_upwards [Local.ae_injective N] with x hi hx
    exact h hi fun i j => by
      have h' := hx i j
      simp only [PiLp.zero_apply, zero_add] at h'
      exact ⟨h'.1, h'.2.le⟩
  rw [he] at h₁
  refine h₁.trans (add_le_add_right ?_ _)
  unfold B
  rw [poissonInt_const_mul ENNReal.ofReal_ne_top, add_sub_assoc, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (GB.poissonInt_upper hn hm hb μ hL) _

def lowWeight (m n β t R ε θ L A : ℝ) (N : ℕ) (x : Fin N → Plane) :=
  if β * cost m n t L x ≤ A * scaleError n β L then
    rewardWeight m n β (muT m n t) (ell m n t) R ε θ L N x else 0

def highWeight (m n β t R ε θ L A : ℝ) (N : ℕ) (x : Fin N → Plane) :=
  if A * scaleError n β L < β * cost m n t L x then
    rewardWeight m n β (muT m n t) (ell m n t) R ε θ L N x else 0

lemma reduce_weight {K θ₀ : ℝ} (hb : 0 < β) (hL : 0 ≤ L)
    (hθ : θ ≤ θ₀ / 2) {N : ℕ} (x : Fin N → Plane)
    (hr : θ₀ * (defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x)).toReal ≤
      cost m n t L x / 2)
    (he : 4 * (K + 1) * scaleError n β L ≤ β * cost m n t L x) :
    rewardWeight m n β (muT m n t) (ell m n t) R ε θ L N x ≤
      ENNReal.ofReal (Real.exp (β / 2 * pT m n t * (L + collar m n)^2 -
        K * scaleError n β L - L ^ 2)) * baseWeight m n (β / 2) (muT m n t) N x := by
  have h₁ := mul_le_mul_of_nonneg_right hθ
    (show 0 ≤ (defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x)).toReal from
      ENNReal.toReal_nonneg)
  have h₂ : L ^ 2 ≤ scaleError n β L := le_add_of_nonneg_right (by positivity)
  rw [rewardWeight, baseWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold cost at he hr
  linarith only [he, h₂, mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left hr hb.le]

theorem sectors (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁)
    (hi : μ₁ ≤ μ₂) (hR : 0 < R) (hε : 0 < ε) :
    ∃ θ₀ A b : ℝ, 0 < θ₀ ∧ 0 < A ∧ 2 ≤ b ∧ ∀ β : ℝ, b ≤ β →
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ → ∀ L : ℝ, 4 ≤ L → ∀ θ : ℝ, θ ≤ θ₀ →
      let Λ := Local.square 0 L
      let E := ENNReal.ofReal (Real.exp (lX m n β (muT m n t) (L - 3) - L^2 - L^2))
      poissonInt Λ (highWeight m n β t R ε θ L A) ≤ E ∧
      poissonInt Λ (rewardWeight m n β (muT m n t) (ell m n t) R ε θ L) ≤
        poissonInt Λ (lowWeight m n β t R ε θ L A) + E := by
  obtain ⟨K, b, hK, hb, h⟩ := half_square hn hm hμ hi
  obtain ⟨θ₀, hθ₀, hr⟩ := reward_cost hn hm hR hε
  let A := 4 * (K + 1)
  refine ⟨θ₀ / 2, A, b, half_pos hθ₀, by unfold A; positivity, hb, ?_⟩
  intro β hβ t ht ht' L hL θ hθ Λ E
  have hp : 0 < β := by linarith
  have hL' : 0 ≤ L := by linarith
  let U := β / 2 * pT m n t * (L + collar m n)^2 - K * scaleError n β L - L ^ 2
  have he : ENNReal.ofReal (Real.exp (U + lX m n (β / 2) (muT m n t) L - L^2)) ≤ E := by
    unfold U E
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h β hβ t ht ht' L hL]))
  have hz : poissonInt Λ (fun _ _ => 0) = 0 := by simp [poissonInt]
  constructor
  · refine le_trans (add_base hn hm (half_pos hp) (muT m n t) hL'
      (F := fun _ _ => 0) (U := U) ?_) (by rw [hz, zero_add]; exact he)
    intro N x hi' hx
    rw [highWeight, zero_add]
    split
    · rename_i he'
      exact reduce_weight hp hL' hθ x (hr hL' ht hi' hx) he'.le
    · exact zero_le
  · refine le_trans (add_base hn hm (half_pos hp) (muT m n t) hL'
      (F := lowWeight m n β t R ε θ L A) (U := U) ?_) (add_le_add_right he _)
    intro N x hi' hx
    rw [lowWeight]
    split
    · exact le_add_of_nonneg_right zero_le
    · rename_i he'
      rw [zero_add]
      exact reduce_weight hp hL' hθ x (hr hL' ht hi' hx) (le_of_not_ge he')

end LJ.Exp.Comparison
