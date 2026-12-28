import LJExp.Comparison.Sectors
import LJExp.Comparison.Defect

/-!
# Reduction to a restricted particle integral

On the exponential comparison scale the boundary correction is smaller
than the thermal scale. Only configurations of scaled excess `O(L²/β)`
need to enter the upper bound. The constant in this restriction is
chosen before the side exponent.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Low LJ.Local LJ.LowStatement PressureSize

variable {m n μ₁ μ₂ R ε α c β L t A θ : ℝ}

def restrictedWeight (m n β t R ε θ L A : ℝ) (N : ℕ) (x : Fin N → Plane) :=
  if β * Gen.excess m n ((Gen.spacing m n / ell m n t) • x) ≤ A * L^2 then
    rewardWeight m n β (muT m n t) (ell m n t) R ε θ L N x else 0

lemma small_boundary (hn : 2 < n) (ha : 0 < α) (hc : 0 < c) :
    ∃ r b : ℝ, 0 < r ∧ 1 ≤ b ∧ ∀ {β L : ℝ}, b ≤ β → Scale α β L →
      4 ≤ L ∧ scaleError n β L ≤ 2 * L^2 ∧ 1 ≤ β * L^2 * Real.exp (-r * β) ∧
      Real.exp (-c * β) ≤ Real.exp (-r * β) := by
  obtain ⟨r, b, hr, hb, h⟩ := large_scale hn ha hc 4
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  obtain ⟨b', hb'⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨r, max b b', hr, hb.trans (le_max_left _ _), ?_⟩
  intro β L hβ hL
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hβ
  obtain ⟨h₄, -, he, hw⟩ := h h₁ hL
  have h₀ := hb.trans h₁
  have h₃ := hb' β h₂
  rw [Real.rpow_one] at h₃
  have h₅ := linear_le n (show 1 ≤ L by linarith)
  refine ⟨h₄, ?_, ?_, he⟩
  · unfold scaleError
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ β by linarith),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg L)]
  · rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₀ (le_trans (by linarith : 1 ≤ L) (h₅.trans hw))

lemma restrict_low (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hb : 0 < β)
    (hL : 0 ≤ L) (hA : 0 < A) (he : scaleError n β L ≤ 2 * L^2) {θ' : ℝ} (hθ : θ ≤ θ') :
    poissonInt (Local.square 0 L) (lowWeight m n β t R ε θ L A) ≤
      poissonInt (Local.square 0 L) (restrictedWeight m n β t R ε θ' L (4*A)) := by
  refine poissonInt_mono_ae (measurableSet_square 0 L) fun N => ?_
  filter_upwards [Local.ae_injective N] with x hi hx
  rw [lowWeight]
  split
  · rename_i hx'
    have hm' : ∀ i, x i ∈ squareBox L := fun i j => by
      have h := hx i j
      simp only [PiLp.zero_apply, zero_add] at h
      exact ⟨h.1, h.2.le⟩
    have h₁ := finite_excess hn hm ht hL hi hm'
    have h₂ : 0 ≤ Gen.excess m n ((Gen.spacing m n / ell m n t) • x) := by
      have hq := div_pos (Gen.spacing_pos hn hm) (ell_pos hn hm (zero_lt_one.trans ht))
      have h : Function.Injective ((Gen.spacing m n / ell m n t) • x) :=
        (smul_right_injective Plane hq.ne').comp hi
      have h₃ := EF_ge hn hm (im ((Gen.spacing m n / ell m n t) • x))
      rw [EF_im hn hm h, card_im h, Fintype.card_fin] at h₃
      exact sub_nonneg.mpr h₃
    have h₃ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left h₂ ht.le).trans h₁) hb.le
    have h₄ : β * Gen.excess m n ((Gen.spacing m n / ell m n t) • x) ≤ 4*A*L^2 := by
      unfold cost at hx'
      linarith only [h₃, hx', mul_le_mul_of_nonneg_left he hA.le]
    rw [restrictedWeight, ite_eq_left h₄, rewardWeight, rewardWeight]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hb.le) ENNReal.toReal_nonneg) _))
  · exact zero_le

private lemma combine {X Y E C F : ℝ} (hC : 0 < C) (hX : 1 ≤ X) (hY : Y ≤ X) :
    ENNReal.ofReal (Real.exp (F + C * Y - E ^ 2)) +
      ENNReal.ofReal (Real.exp (F - E ^ 2 - E ^ 2)) ≤
    ENNReal.ofReal (Real.exp (F + (C+1) * X - E ^ 2)) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  let z := F + C * X - E^2
  have h₁ : F + C * Y - E^2 ≤ z := by unfold z; linarith [mul_le_mul_of_nonneg_left hY hC.le]
  have h₂ : F - E^2 - E^2 ≤ z := by unfold z; nlinarith [sq_nonneg E]
  refine (add_le_add (Real.exp_le_exp.mpr h₁) (Real.exp_le_exp.mpr h₂)).trans ?_
  rw [show F + (C+1) * X - E^2 = z + X by unfold z; ring, Real.exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp X]) (Real.exp_pos _).le

/-- No pressure, Gibbs law, reference integral or high-energy configurations
occur in the remaining estimate. -/
def RestrictedUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ →
    ∀ R ε A : ℝ, 0 < R → 0 < ε → 0 < A →
    ∃ α c C θ b : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < b ∧
    ∀ β : ℝ, b ≤ β → ∃ L : ℝ, Scale α β L ∧
    ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ →
      poissonInt (Local.square 0 L) (restrictedWeight m n β t R ε θ L A) ≤
        ENNReal.ofReal (Real.exp (lX m n β (muT m n t) (L - 3) +
          C * β * L ^ 2 * Real.exp (-c * β) - L ^ 2))

theorem finite_of_restricted (h : RestrictedUpper) : FiniteDefectUpper := by
  intro m n hn hm μ₁ μ₂ hμ hi R ε hR hε
  obtain ⟨θ₀, A, b₀, hθ₀, hA, _, hs⟩ := sectors hn hm hμ hi hR hε
  obtain ⟨α, c, C, θ, b, ha, hc, hC, hθ, hb, hlow⟩ :=
    h m n hn hm μ₁ μ₂ hμ hi R ε (4*A) hR hε (by positivity)
  obtain ⟨r, b₁, hr, _, hbound⟩ := small_boundary hn ha hc
  refine ⟨α, r, C + 1, min θ θ₀, max b (max b₀ b₁), ha, hr, by positivity, lt_min hθ hθ₀,
    hb.trans_le (le_max_left _ _), ?_⟩
  intro β hβ
  obtain ⟨hb', hb''⟩ := max_le_iff.mp hβ
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hb''
  obtain ⟨L, hL, hl⟩ := hlow β hb'
  obtain ⟨h₄, he, hx, hy⟩ := hbound h₁ hL
  have hp := hb.trans_le hb'
  refine ⟨L, hL, ?_⟩
  rintro μ hI t ht rfl
  have h₂ := (hs β h₀ t ht hI L h₄ _ (min_le_right θ θ₀)).2
  have h₃ := (restrict_low hn hm ht hp (by linarith : 0 ≤ L) hA he (min_le_left θ θ₀)).trans
    (hl t ht hI)
  unfold RewardBound
  refine (h₂.trans (add_le_add_left h₃ _)).trans ?_
  rw [mul_assoc C, mul_assoc C, mul_assoc (C+1), mul_assoc (C+1)]
  exact combine hC hx (mul_le_mul_of_nonneg_left hy (by positivity))

end LJ.Exp.Comparison
