import LJExp.Comparison.Sum
import LJExp.Trial.Reduction

/-!
# From bounds on labelled classes to the original exponential statements

The only test used in `LabelledUpper` is at the zero-temperature spacing.
It suffices to control the labels for configurations of excess `O(L²/β)`.
The reward on all other configurations was estimated in `sectors`.
-/

open MeasureTheory Set
open scoped ENNReal
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n R ε θ β μ t L U : ℝ}

private lemma two_terms (X Y L : ℝ) :
    ENNReal.ofReal (Real.exp (X - L^2)) + ENNReal.ofReal (Real.exp (Y - L^2)) ≤
      ENNReal.ofReal (Real.exp (max X Y + 1 - L^2)) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    add_sub_right_comm, Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add (Real.exp_le_exp.mpr (sub_le_sub (le_max_left X Y) le_rfl))
    (Real.exp_le_exp.mpr (sub_le_sub (le_max_right X Y) le_rfl))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

lemma absorb_tail (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hθ : 0 < θ) (hL : 4 ≤ L)
    (h : poissonInt (Local.square 0 L) (rewardWeight m n β μ t R ε θ L) ≤
      ENNReal.ofReal (Real.exp (U + L - L^2)) +
      ENNReal.ofReal (Real.exp (lX m n β μ (L-3) - L^2 - L^2))) :
    RewardBound m n β μ t R ε θ L (U + 2*L) := by
  have h₁ := h.trans (two_terms _ _ _)
  have h₂ := free_le hn hm hb hθ (by linarith : 0 ≤ L) h₁
  have h₃ : lX m n β μ (L-3) - L^2 ≤ U + L := by
    by_contra! hx
    rw [max_eq_right hx.le] at h₂
    nlinarith
  rw [max_eq_left h₃] at h₁
  exact h₁.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

lemma transfer_reward {s ε' : ℝ} (hb : 0 < β) (hθ : 0 < θ)
    (htr : ∀ {S : Config} {x : Plane}, DefectAt m n s R ε S x → DefectAt m n t (2*R) ε' S x)
    (h : RewardBound m n β μ t (2*R) ε' θ L U) :
    RewardBound m n β μ s R ε θ L U := by
  refine le_trans (poissonInt_mono_ae (measurableSet_square 0 L) ?_) h
  intro N
  filter_upwards with x _
  have h₁ : defectCount m n s R ε (Local.square 0 L) (cf x) ≤
      defectCount m n t (2*R) ε' (Local.square 0 L) (cf x) :=
    measure_mono fun _ hx => ⟨hx.1, htr hx.2⟩
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (defectCount_ne_top _ (Subset.refl _)) h₁) (mul_pos hb hθ).le) _))

def LabelledUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ μ₁ μ₂ : ℝ, Gen.e m n < μ₁ → μ₁ ≤ μ₂ → μ₂ < muT m n tp →
      ∀ R ε A : ℝ, 0 < R → 0 < ε → 0 < A →
      ∃ α c C θ b : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < b ∧
      ∀ β : ℝ, b ≤ β → ∃ L : ℝ, Scale α β L ∧
      ∀ t : ℝ, 1 < t → muT m n t ∈ Icc μ₁ μ₂ → ∀ N : ℕ,
        Slices (restrictedWeight m n β t R ε θ L A N) L (3 * α * β)
          (β * pRef m n χ κ η tp β (muT m n t) * L^2 +
            C * β * L^2 * Real.exp (-c * β) - 2*N/L)

private lemma cube_le {α : ℝ} (h : Scale α β L) (hL : 0 ≤ L) :
    L ^ 3 ≤ Real.exp (3 * α * β) := by
  have h' : L ≤ Real.exp (α * β) := by
    rcases h with h | h
    · exact h.le
    · rw [h]; exact Nat.floor_le (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hL h' 3).trans_eq ?_
  rw [← Real.exp_nat_mul]; push_cast; congr 1; ring

theorem exponential_of_labels (h : LabelledUpper) : ExponentialBounds := by
  apply Trial.exponentialBounds_of_upper
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁, hk₁, h₁⟩ := h m n hn hm χ hχ tp htp
  obtain ⟨k₂, hk₂, h₂⟩ := Reference.maxima hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk'
  obtain ⟨e₁, he₁, h₃⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨e₂, he₂, he₂', h₄⟩ := h₂ κ hk (hk'.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro η he he' μ₁ μ₂ hμ hi htp' R ε hR hε
  have hη := he'.trans (min_le_right _ _)
  obtain ⟨D,hD,hmax⟩ := h₄ η he hη μ₁ hμ
  obtain ⟨ε', b₀, heps, hb₀, htr⟩ := Reference.transfer hn hm hR hε hD
  have hR' : 0 < 2*R := by positivity
  obtain ⟨θ₀, A, b₁, hθ₀, hA, _, hs⟩ := sectors hn hm hμ hi hR' heps
  obtain ⟨α, c, C, θ, b, ha, hc, hC, hθ, hb, hlow⟩ :=
    h₃ η he (he'.trans (min_le_left _ _)) μ₁ μ₂ hμ hi htp' (2*R) ε' (4*A) hR' heps (by positivity)
  obtain ⟨r, b₂, hr, _, hg⟩ := large_scale hn ha hc 4
  obtain ⟨_, b₃, _, _, hsmall⟩ := small_boundary hn ha hc
  let B := max b (max b₀ (max b₁ (max b₂ b₃)))
  have hθ' := lt_min hθ hθ₀
  refine ⟨α, r, C + 2, min θ θ₀, B, ha, hr, by positivity, hθ',
    hb.trans_le (le_max_left _ _), ?_⟩
  intro β hβ
  simp only [B, max_le_iff] at hβ
  obtain ⟨hb', hβ₀, hβ₁, hβ₂, hβ₃⟩ := hβ
  obtain ⟨L,hL,hl⟩ := hlow β hb'
  have hp := hb.trans_le hb'
  obtain ⟨h₄, _, hf, hw⟩ := hg hβ₂ hL
  have he' := (hsmall hβ₃ hL).2.1
  have hl' : 0 < L := by linarith
  refine ⟨L,hL,?_⟩
  intro μ hI s htest
  obtain ⟨t,⟨ht,rfl⟩,-⟩ := exists_unique_t hn hm (hμ.trans_le hI.1)
  have hM := hmax β (hb₀.trans hβ₀) t ht hI.1 (hI.2.trans htp'.le)
  refine transfer_reward hp hθ' (htr (hη.trans he₂') hβ₀ ht hM htest) ?_
  have h₅ := (hs β hβ₁ t ht hI L h₄ _ (min_le_right θ θ₀)).2
  have h₆ := (restrict_low hn hm ht hp hl'.le hA he' (min_le_left θ θ₀)).trans
    (restricted_sum hn hm hl' (cube_le hL hl'.le) (hl t ht hI))
  have h₇ := absorb_tail hn hm hp hθ' h₄ (h₅.trans (add_le_add_left h₆ _))
  refine h₇.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h₈ := (PressureSize.linear_le n (by linarith : 1 ≤ L)).trans hw
  have h₉ := le_mul_of_one_le_left hl'.le (hb₀.trans hβ₀)
  linarith only [h₉, mul_le_mul_of_nonneg_left h₈ hp.le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ C * β * L^2 by positivity)]

end LJ.Exp.Comparison
