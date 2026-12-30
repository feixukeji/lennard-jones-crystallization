import LJExp.Finite.Exact.Compare

/-!
# Critical-density hard squares up to exponential side length

The comparison spacing can be taken just below the ground-state spacing.
At this density the entire area discrepancy is a surface error, for every
bounded nonnegative stress coefficient. The residual is solely the centred
integral on the retained sites.
-/

open Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)
open LowStatement (squareBox)

variable {N : ℕ} {m n t tp β σ J C L r R ε : ℝ} {χ : ℝ → ℝ}

private lemma stress_bound (hn : 2 < n) (hm : n < m) (htp : 1 < tp) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Ioo 1 tp, gT m n t ≤ G := by
  have htp' := zero_lt_one.trans htp
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hmn := sub_pos.mpr hm
  refine ⟨|Gen.e m n| * (n*m/2) * tp^(m/n)/(m-n),by positivity,?_⟩
  intro t ht
  have ht' := zero_lt_one.trans ht.1
  rw [gT_eq hn hm ht']
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hmn.le
  exact (sub_le_self _ ht'.le).trans (Real.rpow_le_rpow ht'.le ht.2.le (by positivity))

def side (m n : ℝ) (N : ℕ) := √(N/rT m n 1)

private lemma critical_surplus (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hJ : 0 < J) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ β : ℝ, 1 ≤ β → ∀ t ∈ Ioo 1 tp,
      t ≤ 1 + 1/√N → ∀ σ ∈ Icc 0 J,
        surplus m n β t (side m n N + 1) σ N ≤ D*β*N*bn n √N := by
  obtain ⟨G,hG,hg⟩ := stress_bound hn hm htp
  let r := rT m n 1
  let d := 1+Comparison.collar m n
  have hd : 0 < d := add_pos one_pos (Comparison.collar_pos _ _)
  have hr : 0 < r := rT_pos hn hm one_pos
  let q := (√r)⁻¹
  have hq : 0 < q := by unfold q; positivity
  let A := 1+2*r*(2*q*d+d^2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(G+J)*A + (q+1) + 2/q,by positivity,?_⟩
  intro N hN β hb t ht ht' σ hσ
  let s := √(N:ℝ)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hs₀ := zero_lt_one.trans_le hs
  have hs' : s^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  let L := side m n N
  have he : L = s*q := by unfold L side; rw [Real.sqrt_div (Nat.cast_nonneg _),div_eq_mul_inv]
  have hL : 0 < L := he.symm ▸ mul_pos hs₀ hq
  have he' : r*L^2 = N := by
    change r * √((N:ℝ)/r)^2 = _
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
  have h₁ : rT m n t - r ≤ r/s := by
    refine (rT_rate hn hm le_rfl ht.1.le).trans ?_
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have h₂ : rT m n t ≤ 2*r := by linarith [div_le_self hr.le hs]
  have h₃ : (rT m n t-r)*L^2 ≤ s := by
    refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
    rw [div_mul_eq_mul_div,he',← hs',pow_two,mul_div_cancel_right₀ _ hs₀.ne']
  have h₄ : rT m n t*(L+d)^2 - N ≤ A*s := by
    have h₅ : 2*L*d+d^2 ≤ (2*q*d+d^2)*s := by
      rw [he]; linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg d)]
    have h₆ := mul_le_mul h₂ h₅ (by positivity) (by positivity)
    unfold A
    linarith only [h₃,h₆,he']
  have hp := zero_lt_one.trans_le hb
  have h₅ : β*gT m n t + σ ≤ (G+J)*β := by
    linarith only [hσ.2,mul_le_mul_of_nonneg_right hb hJ.le,mul_le_mul_of_nonneg_left (hg t ht) hp.le]
  have h₆ := mul_le_mul_of_nonneg_left h₄ (add_nonneg
    (mul_nonneg hp.le (gT_nonneg hn hm ht.1.le)) hσ.1)
  have h₇ := mul_le_mul_of_nonneg_right h₅ (mul_pos hA hs₀).le
  have h₈ : 2*N/(L+1) ≤ (2/q)*s := by
    rw [div_le_iff₀ (by positivity),he,← hs']
    field_simp
    nlinarith
  have h₉ : L+1 ≤ (q+1)*s := by rw [he]; linarith
  have h₁₀ : s ≤ N * bn n s := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (inv_le_bn n hs) (Nat.cast_nonneg _))
    rw [← hs',← mul_div_assoc,mul_one,pow_two,mul_div_cancel_right₀ _ hs₀.ne']
  change (β*gT m n t+σ)*(rT m n t*(L+1+Comparison.collar m n)^2-N)+ (L+1)+2*N/(L+1) ≤ _
  rw [add_assoc L 1]
  change (β*gT m n t+σ)*(rT m n t*(L+d)^2-N)+ (L+1)+2*N/(L+1) ≤ _
  have h₁₁ := mul_le_mul_of_nonneg_left h₁₀
    (show 0 ≤ ((G+J)*A+(q+1)+2/q)*β by positivity)
  linarith only [h₆,h₇,h₈,h₉,h₁₁,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (q+1+2/q)*s by positivity)]

theorem critical_square (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ κ₀ τ K δ : ℝ, 0 < κ₀ ∧ 0 < τ ∧ 0 < K ∧ 0 < δ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ b : ℝ, 0 < b → b ≤ 1/50 →
    ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → √N ≤ cap (α/2) β →
    ∀ t ∈ Ioo 1 tp, t ≤ 1+δ → t ≤ 1+1/√N → ∀ σ ∈ Icc 0 J,
      let L := side m n N
      ee (α*β/K*N * canonMean β (squareBox L) (N := N) (Gen.energy m n)
        (hardFraction m n R ε)) ≤ ee (C*β*N*bn n √N) *
        vibrationRatio (canonical m n β t (L+1)) p χ κ (Real.exp (α*β)) J σ := by
  have hr := rT_pos hn hm one_pos
  obtain ⟨k,τ,K,δ,hk,hτ,hK,hδ,h⟩ := compare_square hn hm hχ htp
    (show 0 < 4/√(rT m n 1) by positivity) hR hε
  refine ⟨k,τ,K,δ,hk,hτ,hK,hδ,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,C,hr',hC,h₁⟩ := h κ hκ hκ' b hb hb'
  refine ⟨r,hr',?_⟩
  intro p hp hpr hpτ hpk J hJ
  obtain ⟨α₀,hα₀,h₂⟩ := h₁ p hp hpr hpτ hpk J hJ
  obtain ⟨D,hD,h₃⟩ := critical_surplus hn hm htp hJ
  refine ⟨α₀,C+D,hα₀,by positivity,?_⟩
  intro α hα hα'
  have htop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hα))
  filter_upwards [h₂ α hα hα',eventually_ge_atTop 1,htop.eventually_ge_atTop
    ((√(rT m n 1))⁻¹ + 1)] with β hu hβ hB N hN hcap t ht ht' ht'' σ hσ L
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hc : √N ≤ cap α β := hcap.trans (Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have h₄ : L+1 ≤ Real.exp (α*β) := by
    let B := Real.exp (α/2*β)
    have h₅ : √N ≤ B := hcap.trans (Nat.floor_le (Real.exp_pos _).le)
    have h₆ : (√(rT m n 1))⁻¹ + 1 ≤ B := hB
    have he : Real.exp (α*β) = B^2 := by unfold B; rw [pow_two,← Real.exp_add]; congr 1; ring
    rw [he,show L = √N * (√(rT m n 1))⁻¹ by
      unfold L side; rw [Real.sqrt_div (Nat.cast_nonneg _),div_eq_mul_inv]]
    linarith only [mul_le_mul h₅ h₆ (by positivity) (Real.exp_pos _).le,hs]
  have h₅ : squareBox L ⊆ Local.square 0 (L+1) := by
    intro x hx i
    simp only [PiLp.zero_apply,zero_add]
    exact ⟨(hx i).1,by linarith [(hx i).2]⟩
  have h₆ := hu t ht ht' _ hr le_rfl N hN _ (Low.hardBox_square hr hN) _ hs hc
    le_rfl _ (by linarith : 1 ≤ L+1) h₄ h₅ σ hσ
  refine h₆.trans (mul_le_mul_left (ee_mono ?_) _)
  linarith only [h₃ hN _ hβ t ht ht'' σ hσ]

end LJ.Exp.Finite.Exact
