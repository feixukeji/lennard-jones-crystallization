import LJExp.Comparison.Canonical
import LJExp.Comparison.Assembly
import LJExp.Reference.Main

/-! # Reducing the pressure and defect estimates to matched particle counts -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.LowStatement

private lemma end_error {C K L β X Y P : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hb : 1 ≤ β) (hL : 0 ≤ L)
    (hx : X ≤ Y) (hy : L ≤ L^2 * Y) :
    β * P * L^2 + (C * β * L^2 * X + K*β*L) + 2*L ≤
      β * P * L^2 + (C+K+2) * β * L^2 * Y := by
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ C * β * L^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ K*β by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hb)
  linarith only [h₁,h₂,h₃,le_mul_of_one_le_left hL hb]

/-- In the canonical estimate `μ = 0`. The square need only be estimated
at counts for which `r_s (L+collar)² = N` with `1 < s < tp`. -/
theorem exponential_of_matched (h : MatchedUpper) : ExponentialBounds := by
  apply Trial.exponentialBounds_of_upper
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁,hk₁,h₁⟩ := h m n hn hm χ hχ tp htp
  obtain ⟨k₂,hk₂,h₂⟩ := Reference.maxima hn hm hχ htp
  obtain ⟨k₃,hk₃,h₃⟩ := reference_linear hn hm hχ htp
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), ?_⟩
  intro κ hk hk'
  obtain ⟨hk₁',hk'⟩ := le_min_iff.mp hk'
  obtain ⟨hk₂',hk₃'⟩ := le_min_iff.mp hk'
  obtain ⟨e₂,he₂,he₂',heM⟩ := h₂ κ hk hk₂'
  obtain ⟨e₃,he₃,heR⟩ := h₃ κ hk hk₃'
  refine ⟨min e₂ e₃, lt_min he₂ he₃, ?_⟩
  intro η he he' μ₁ μ₂ hμ hi htp' R ε hR hε
  obtain ⟨he₁,he₀⟩ := le_min_iff.mp he'
  obtain ⟨D,hD,hmax⟩ := heM η he he₁ μ₁ hμ
  obtain ⟨ε₀,b₀,hε₀,hb₀,htr⟩ := Reference.transfer hn hm hR hε hD
  have hR' : 0 < 2*R := by positivity
  obtain ⟨θ₀,A,b₁,hθ₀,hA,_,hs⟩ := sectors hn hm hμ hi hR' hε₀
  obtain ⟨ε₁,b₂,hε₁,_,hN⟩ := matched_test hn hm hμ hi htp htp' (show 0 < 2*A by positivity)
    hR' hε₀
  obtain ⟨α,c,C,θ,b,ha,hc,hC,hθ,hb,hbox⟩ :=
    h₁ κ hk hk₁' (2*(2*R)) ε₁ (by positivity) hε₁
  obtain ⟨r,b₃,hr,_,hg⟩ := large_scale hn ha hc 4
  obtain ⟨_,b₄,_,_,hsmall⟩ := small_boundary hn ha hc
  obtain ⟨_,J,b₅,_,hJ,_,hJ'⟩ := heR η he he₀ μ₁ μ₂ hμ hi htp' R ε hR hε
  obtain ⟨P,hP,hp⟩ := PressureSize.pressure_bounded hn hm
    (show 0 ≤ max |μ₁| |μ₂| from (abs_nonneg _).trans (le_max_left _ _))
  let K := (P+J) * (2 * collar m n + collar m n ^ 2) + rT m n tp * (1+collar m n)^2
  have hd := collar_pos m n
  have hK : 0 < K := by
    have hrt := rT_pos hn hm (zero_lt_one.trans htp)
    unfold K; positivity
  let B := max b (max b₀ (max b₁ (max b₂ (max b₃ (max b₄ b₅)))))
  have hθ' := lt_min hθ hθ₀
  refine ⟨α,r,C+K+2,min θ θ₀,B,ha,hr,by positivity,hθ',hb.trans_le (le_max_left _ _),?_⟩
  intro β hβ
  simp only [B, max_le_iff] at hβ
  obtain ⟨hb',hβ₀,hβ₁,hβ₂,hβ₃,hβ₄,hβ₅⟩ := hβ
  obtain ⟨L,hL,hl⟩ := hbox β hb'
  have hb1 := hb₀.trans hβ₀
  have hb0 := zero_lt_one.trans_le hb1
  obtain ⟨h₄,_,hf,hw⟩ := hg hβ₃ hL
  have hscale := (hsmall hβ₄ hL).2.1
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  refine ⟨L,hL,?_⟩
  intro μ hI v htest
  obtain ⟨t,⟨ht,rfl⟩,-⟩ := exists_unique_t hn hm (hμ.trans_le hI.1)
  have hM := hmax β hb1 t ht hI.1 (hI.2.trans htp'.le)
  refine transfer_reward hb0 hθ' (htr (he₁.trans he₂') hβ₀ ht hM htest) ?_
  let Q := pRef m n χ κ η tp β (muT m n t)
  obtain ⟨hmx,hte,-⟩ := hJ' β hβ₅ _ hI
  have hQ : Q ≤ P + J := by
    have h₁ := hp hb1 (abs_le_max_abs_abs hI.1 hI.2)
    have h₂ := div_le_self hJ.le hb1
    unfold Q
    linarith only [h₁,h₂,(abs_le.mp hte).1]
  let U := β * Q * L^2 + (C * β * L^2 * Real.exp (-c*β) + K*β*L)
  have hlow (N : ℕ) :
      squareTerm L (lowWeight m n β t (2*R) ε₀ (min θ θ₀) L A N) ≤
        ENNReal.ofReal (Real.exp (U - N/L)) := by
    by_cases ho : Occupied m n β t L (2*A) N
    · obtain ⟨s,hs',heq,hchange⟩ := hN hβ₂ hL₀.le ht hI N ho
      have hcost := padded_upper hL₁ hb1 hn hm he hs' heq hmx hQ (by positivity)
      refine (canonical_term hb0 hθ' (min_le_left _ _) hchange).trans ?_
      refine (mul_le_mul_right (hl N s hs' heq) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      unfold U K Q
      linarith only [hcost]
    · rw [unoccupied hA hscale ho]; exact zero_le
  have h₅ := (hs β hβ₁ t ht hI L h₄ _ (min_le_right θ θ₀)).2
  have h₆ := sum_squareTerms hL₀ hlow
  have h₇ := absorb_tail hn hm hb0 hθ' h₄ (h₅.trans (add_le_add_left h₆ _))
  exact h₇.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (sub_le_sub (end_error hC hK hb1 hL₀.le hf ((PressureSize.linear_le n hL₁).trans hw)) le_rfl)))

end LJ.Exp.Comparison
