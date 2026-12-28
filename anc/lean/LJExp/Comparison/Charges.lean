import LJExp.Comparison.Strain

/-!
# The cost of the word and the reward, charged at the class mean

The tolerance of the test that propagates to `(R,ε)` is fixed before
the finer tolerance of the code. The reward is evaluated at a member
of the class; the energy and the strain are evaluated at the mean.
-/

open Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.LowStatement Labels

variable {m n t L R ε q τ : ℝ} {N : ℕ} {x : Fin N → Plane}

lemma resc_twice {a ℓ : ℝ} (ha : 0 < a) (hl : 0 < ℓ) (x : Fin N → Plane) :
    Gen.resc a ((a / ℓ) • x) = Gen.resc ℓ x := by
  funext i
  rw [Gen.resc, Gen.resc, Pi.smul_apply, smul_smul, show aLJ / a * (a / ℓ) = aLJ / ℓ by field_simp]

theorem charge_uniform (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t : ℝ}, 0 ≤ L → 1 < t →
      ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ squareBox L) →
        0 ≤ cost m n t L x ∧
        (∀ q : ℝ, q ≤ 1/50 → strain q (Gen.resc (ell m n t) x) ≤ C * cost m n t L x) ∧
        (∀ τ : ℝ, 0 < τ → τ ≤ 1/50 → τ^2 * failures τ (Gen.resc (ell m n t) x) ≤
          C * cost m n t L x) := by
  obtain ⟨K,hK,h⟩ := Local.card_nonhex_gen (Gen.pair hn hm)
  obtain ⟨D,hD,hs⟩ := strain_free hn hm
  have ha := Gen.spacing_pos hn hm
  refine ⟨2*(K+D), by positivity, ?_⟩
  intro L t hL ht N x hi hx
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  let y := (Gen.spacing m n / ell m n t) • x
  have hy : Function.Injective y := (smul_right_injective Plane (div_pos ha hl).ne').comp hi
  have hz : 0 ≤ Gen.excess m n y := by
    have h₁ := Low.EF_ge hn hm (Low.im y)
    rw [Low.EF_im hn hm hy, Low.card_im hy, Fintype.card_fin] at h₁
    exact sub_nonneg.mpr h₁
  have hE : Gen.excess m n y ≤ 2 * cost m n t L x :=
    (le_mul_of_one_le_left hz ht.le).trans (finite_excess hn hm ht hL hi hx)
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ K+D by positivity)
  rw [← resc_twice ha hl x]
  refine ⟨by linarith, ?_, ?_⟩
  · intro q hq
    exact (hs hy q hq).trans (by linarith only [hE', mul_nonneg hK.le hz])
  · intro τ ht₀ ht₁
    have h₁ := h τ ht₀ ht₁ _ _ (Gen.resc_injective ha hy)
    rw [Gen.sq_resc ha, ← Gen.excess_eq hn hm hy] at h₁
    rw [failures, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg τ)).trans ?_
    rw [show τ^2 * (K * (τ^2)⁻¹ * Gen.excess m n y) = K * Gen.excess m n y by field_simp]
    linarith only [hE', mul_nonneg hD.le hz]

lemma failure_transfer (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ s K : ℝ, 0 < s ∧ s ≤ 1/50 ∧ 0 < K ∧ ∀ {L ℓ : ℝ}, 0 < ℓ →
      ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x →
      (defectCount m n ℓ R ε (Local.square 0 L) (cf x)).toReal ≤ K * failures s (Gen.resc ℓ x) := by
  have ha := Gen.spacing_pos hn hm
  have he := lt_min hε (show 0 < Gen.spacing m n / 4 by positivity)
  obtain ⟨s,K,hs,hs',hK,h⟩ := Finite.propagate_hard ha hR he
  refine ⟨s,K,hs,hs',hK,?_⟩
  intro L ℓ hl N x hi
  have h₁ := h ((Gen.spacing m n / ℓ) • x)
  rw [resc_twice ha hl] at h₁
  exact (cf_count ha hl hR hi).trans h₁

theorem mean_cost (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ τ D : ℝ, 0 < τ → τ ≤ s → τ ≤ 1/50 →
    ∃ H : ℝ, 0 < H ∧ ∀ {L t : ℝ}, 0 ≤ L → 1 < t →
      ∀ {N : ℕ} {x y : Fin N → Plane}, Function.Injective x → Function.Injective y →
        (∀ i, y i ∈ squareBox L) →
        ∀ {K : Fin N → Prop} {b q e C B : ℝ} {w : Bits}, q ≤ 1/50 →
        AtMean K τ b q D e C B w (Gen.resc (ell m n t) x) (Gen.resc (ell m n t) y) →
        (kCount K : ℝ) + strain q (Gen.resc (ell m n t) y) +
          (defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x)).toReal ≤ H * cost m n t L y := by
  obtain ⟨A,hA,ha⟩ := charge_uniform hn hm
  obtain ⟨s,J,hs,hs',hJ,hj⟩ := failure_transfer hn hm hR hε
  refine ⟨s,hs,?_⟩
  intro τ D ht₀ hτ ht₁
  have hD : 0 < borderConst D := by unfold borderConst; positivity
  refine ⟨borderConst D * (A / τ^2) + A + J * (A / s^2), by positivity, ?_⟩
  intro L t hL ht N x y hx hy hy' K b q e C B w hq h
  obtain ⟨_,h₁,h₂⟩ := ha hL ht hy hy'
  have h₃ (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/50) :
      (failures u (Gen.resc (ell m n t) y) : ℝ) ≤ A / u^2 * cost m n t L y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h₂ u hu hu'
  have h₄ := h.charge.trans (mul_le_mul_of_nonneg_left (h₃ τ ht₀ ht₁) hD.le)
  have h₅ := (hj (L := L) (ell_pos hn hm (zero_lt_one.trans ht)) hx).trans
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (failure_count (h.failed s hτ hs'))).trans
      (h₃ s hs hs')) hJ.le)
  exact (add_le_add (add_le_add h₄ (h₁ q hq)) h₅).trans_eq (by ring)

/-- The word length, integration over the fixed points, the defect reward
and an additional logarithmic error all fit in half of the static charge. -/
lemma absorb_code {E k S z H C J B α β l : ℝ}
    (hk : 0 ≤ k) (hs : 0 ≤ S) (hz : 0 ≤ z) (hH : 0 < H)
    (hC : 0 < C) (hJ : 0 ≤ J) (ha : 0 < α) (hb : 0 < β) (hB : B ≤ Real.exp (α * β))
    (hB' : 1 ≤ B) (hlog : Real.log 2 ≤ α * β)
    (hsmall : (2 * C * Real.log 2 + 3 + 2*J + 1) * α * H ≤ 1/2)
    (hl : l ≤ C * Real.log (2*B) * (k+S)) (he : k + S + z ≤ H * E) :
    Real.log 2 * l + 3*α*β*k + α*β*z + J * Real.log (2*B) * (k+S) ≤ β * E / 2 := by
  have h₀ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₁ : Real.log (2*B) ≤ 2*α*β := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith only [hlog, Real.log_le_iff_le_exp (by linarith : 0 < B) |>.mpr hB]
  have hp := nonneg_of_mul_nonneg_right ((show 0 ≤ k+S+z by positivity).trans he) hH
  have h₂ := mul_le_mul_of_nonneg_left hl h₀.le
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (C*Real.log 2+J)*(k+S) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (2*C*Real.log 2+3+2*J+1)*α*β by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ β * E by positivity)
  linarith only [h₂,h₃,h₄,h₅, show 0 ≤ α*β*k by positivity,
    show 0 ≤ α*β*S by positivity, show 0 ≤ (2*C*Real.log 2+3+2*J)*α*β*z by positivity]

end LJ.Exp.Comparison
