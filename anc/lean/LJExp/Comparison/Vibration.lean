import LJExp.Comparison.Price
import LJExp.Consequences

/-!
# From the retained-site vibration estimate to Theorem 1.8

The density parameter is chosen by the particle count. The required
comparison only involves the upper side of the centred integral. Any
power saving in the side length suffices. The two tolerances, the
removal radius, the side exponent and finally the temperature threshold
are chosen in that order.
-/

open Set Filter
noncomputable section
namespace LJ.Exp.Comparison
open LJ Dictionary

/-- The estimate for the actual labelled means, proved in `Crystallization.lean`. The second
mark `b` precedes the choice of the deletion radius. -/
def KeptUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ b : ℝ, 0 < b ∧ b ≤ 1/50 ∧ ∀ r τ : ℝ, 10 ≤ r → 0 < τ →
        ∃ p : Geometry, p.τ₀ = b ∧ r ≤ p.r ∧ p.τ ≤ τ ∧ p.δ/(1-p.δ) ≤ κ ∧
        ∃ J d α₀ : ℝ, 0 < J ∧ 0 < d ∧ d ≤ 1 ∧ 0 < α₀ ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ᶠ β : ℝ in atTop,
          let L := Real.exp (α * β)
          ∀ (N : ℕ) (s : ℝ), s ∈ Ioo 1 tp → rT m n s = densityBox m n L N →
            ∀ c : Fiber N, c.Facts (canonical m n β s L) p →
              Vibrations (canonical m n β s L) p χ κ J (J * L ^ (2-d)) c

private lemma choose_exponent {C J H α₀ : ℝ} (hc : 0 < C) (hj : 0 < J)
    (hh : 0 < H) (ha : 0 < α₀) :
    ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧
      (2*C*Real.log 2 + 3 + 2*(J+2) + 1) * α * H ≤ 1/2 := by
  let K := 2*C*Real.log 2 + 3 + 2*(J+2) + 1
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min α₀ (1/2/(K*H)), lt_min ha (by positivity), min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ (mul_pos hk hh)).mp (min_le_right α₀ (1/2/(K*H)))
  unfold K at *
  linarith only [h]

private lemma large_beta {α : ℝ} (ha : 0 < α) (F : ℝ) :
    ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ Real.log 2 ≤ α * β ∧ Real.log β + F ≤
      2 * Real.log (2 * Real.exp (α * β)) := by
  obtain ⟨b,hb,h⟩ := Low.exists_log_le ha
  have ht : Tendsto (fun β : ℝ => α * β) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [eventually_ge_atTop b, ht.eventually_ge_atTop (Real.log 2),
    ht.eventually_ge_atTop F] with β hβ hl hF
  refine ⟨hb.trans hβ, hl, ?_⟩
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith only [h β hβ, hF, Real.log_pos (by norm_num : (1:ℝ) < 2)]

private lemma error_le {J D α β d : ℝ} (hJ : 0 < J) (hD : 0 < D)
    (ha : 0 < α) (hb : 1 ≤ β) (hd : d ≤ 1) {N : ℕ}
    (hN : (N : ℝ) ≤ D * Real.exp (α*β) ^ 2) :
    let L := Real.exp (α*β)
    J * L ^ (2-d) + N/L ≤ (J+D) * β * L^2 * Real.exp (-(α*d)*β) := by
  intro L
  have hl : 1 ≤ L := Real.one_le_exp (by positivity)
  have hp : 0 < L := Real.exp_pos _
  have h₁ : (N : ℝ)/L ≤ D * L := by
    rw [div_le_iff₀ hp]
    exact hN.trans_eq (by unfold L; ring)
  have h₂ : L ≤ L ^ (2-d) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have h₃ : L ^ (2-d) = L^2 * Real.exp (-(α*d)*β) := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_two]
    unfold L
    rw [← Real.exp_mul]; congr 2; ring
  refine (add_le_add le_rfl (h₁.trans (mul_le_mul_of_nonneg_left h₂ hD.le))).trans ?_
  rw [← add_mul, h₃]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (J+D)*L^2*Real.exp (-(α*d)*β)
    by positivity)]

theorem matched_of_vibration (hv : KeptUpper) : MatchedUpper := by
  intro m n hn hm χ hχ tp htp
  obtain ⟨k₁,hk₁,h₁⟩ := hv m n hn hm χ hχ tp htp
  obtain ⟨k₂,e,F,hk₂,he,_,_,h₂⟩ := Reference.bounded hn hm hχ htp
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hk hk' R ε hR hε
  obtain ⟨b,hb,hb',h₃⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨r,hr,hrem⟩ := trim_control hn hm htp hb hb'
  obtain ⟨τ,hτ,hcost⟩ := cost_control hn hm hR hε
  obtain ⟨p,hp,hpr,hpt,hpk,J,d,α₀,hJ,hd,hd',ha₀,hvib⟩ := h₃ r τ hr hτ
  obtain ⟨H,hH,hcharge⟩ := hcost p hpt
  obtain ⟨α,ha,ha',hsmall⟩ := choose_exponent (coefficient_pos m n tp p.δ) hJ hH ha₀
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((large_beta ha F).and (hvib α ha ha'))
  let D := rT m n tp * (1 + collar m n)^2
  have hD : 0 < D := by
    have hrt := rT_pos hn hm (zero_lt_one.trans htp)
    have hc := collar_pos m n
    unfold D; positivity
  refine ⟨α,α*d,J+D,α,max 1 B,ha,mul_pos ha hd,by positivity,ha,by positivity,?_⟩
  intro β hβ
  obtain ⟨⟨hβ₁,hlog,hF⟩,hclass⟩ := hB β ((le_max_right _ _).trans hβ)
  have hβ₀ := zero_lt_one.trans_le hβ₁
  let L := Real.exp (α * β)
  have hl : 1 ≤ L := Real.one_le_exp (mul_pos ha hβ₀).le
  have hl' : 0 < L := Real.exp_pos _
  have hcube : L^3 ≤ Real.exp (3*α*β) := by
    unfold L; rw [← Real.exp_nat_mul]; push_cast; exact le_of_eq (by congr 1; ring)
  refine ⟨L, Or.inl rfl, ?_⟩
  intro N s hs hN
  have hf := h₂ hk (hk'.trans (min_le_right _ _)) hβ₀
    (show s ∈ Icc (1-e) tp from ⟨by linarith [hs.1],hs.2.le⟩)
  have hf' : Real.log β - fBeta m n χ κ β (ell m n s) ≤ 2 * Real.log (2*L) := by
    unfold L; linarith only [hF, (abs_le.mp hf).1]
  have hslices : Slices (rewardWeight m n β 0 (ell m n s) R ε α L N) L (3 * α * β)
      (N * siteFree m n χ κ β s + J * L ^ (2-d)) := by
    refine canonical_of_log hn hm hβ₀ hs.1 hl p fun c f =>
      class_price hn hm hβ₀ hs hl hN hχ hk hpk hf' ha le_rfl hlog hJ hH hsmall f
        (hcharge hs.1 hl f) (hrem p hp hpr hs hl f) (hclass N s hs hN c f)
  have err := error_le hJ hD ha hβ₁ hd' (matched_number hn hm hl hs hN)
  refine (canonical_from_slices hn hm hl' hcube hslices).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [add_assoc]
  exact add_le_add_right err _

/-- This implication does not assume any pressure or defect estimates. -/
theorem of_vibration (hv : KeptUpper) : ExponentialBounds ∧ DefectUpper ∧ SixFold := by
  have h := exponential_of_matched (matched_of_vibration hv)
  exact ⟨h, h.defects, h.sixfold⟩

end LJ.Exp.Comparison
