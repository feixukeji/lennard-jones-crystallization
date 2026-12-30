import LJExp.Six.Compress

/-! # A quadratic defect reward in the thermodynamic limit -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n t s A B R ε μ₂ β η : ℝ}

lemma Mix.square (h : Mix m n t s A B) (hn : 2 < n) (hm : n < m)
    (ht : 1 < t) (hs : 1 < s) (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x →
      (∀ i, x i ∈ Local.square 0 L) →
      A * Gen.excess m n (scale (Gen.spacing m n / ell m n t) x) ≤
        Gen.energy m n x - muT m n t * N + (pT m n t + η) * L ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  let d := ell m n s / ell m n t
  have hd : 0 < d := div_pos (ell_pos hn hm hs0) (ell_pos hn hm ht0)
  obtain ⟨_, _, _, hE⟩ := square_energy hn hm hs.le
  have h1 := hE (η / (B*d^2)) (by positivity)
  have h2 : Tendsto (fun L => d*L) atTop atTop := tendsto_id.const_mul_atTop hd
  filter_upwards [h2.eventually h1] with L hL N x hi hx
  let y := scale d x
  have hy : Function.Injective y := fun _ _ he => hi (smul_right_injective Plane hd.ne' he)
  have sub : (im y : Set Plane) ⊆ squareBox (d*L) := by
    intro z hz
    obtain ⟨i, rfl⟩ := Low.mem_im.mp hz
    intro j
    have h3 := hx i j
    change 0 ≤ x i j ∧ x i j < 0 + L at h3
    change d * x i j ∈ Icc 0 (d * L)
    exact ⟨mul_nonneg hd.le h3.1, mul_le_mul_of_nonneg_left (by linarith [h3.2]) hd.le⟩
  obtain ⟨δ, hY, hδ⟩ := hL
  obtain ⟨_, _, hc⟩ := hY _ sub
  have h3 := hδ _ sub
  rw [card_im hy, Fintype.card_fin, EF_im hn hm hy] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (show muT m n s * N - Gen.energy m n y ≤
      (pT m n s + η/(B*d^2))*(d*L)^2 by linarith [hc.nonneg]) hB.le
  rw [show B*((pT m n s + η/(B*d^2))*(d*L)^2) = (pT m n t + η)*L^2 by
    rw [h.press hn hm ht0 hs0]; change _ = (B * pT m n s * d^2 + η)*L^2
    field_simp] at h4
  rw [h.energy hn hm ht0 hs0 x, h.mu hn hm ht0 hs0]
  unfold Gen.excess
  unfold y d at h4
  linarith

theorem reward (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₂) (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 1 < t → muT m n t ≤ μ₂ →
      ∀ β : ℝ, 0 < β → ∀ ε : ℝ, 0 < ε → ε ≤ Gen.spacing m n / 4 →
      ∀ᶠ L : ℝ in atTop, RewardBound m n β (muT m n t) (ell m n t) R ε
        (a * ε^2) L ((β * pT m n t + 2) * L^2) := by
  obtain ⟨s, b, hs, hb, hmix⟩ := mixing hn hm hμ
  obtain ⟨K, hK, hk⟩ := Gen.localOrder m n hn hm
  let H := K * max R (Gen.spacing m n) ^ 6
  have hH : 0 < H := by unfold H; positivity
  refine ⟨b/H, by positivity, fun t ht hu β hβ ε hε hε' => ?_⟩
  obtain ⟨A, B, hA, hB, he⟩ := hmix t ht hu
  have ha := Gen.spacing_pos hn hm
  have hl := ell_pos hn hm (show 0 < t by linarith)
  filter_upwards [he.square hn hm ht hs hB (inv_pos.mpr hβ), eventually_gt_atTop (0 : ℝ)] with L hL hl'
  let W := ENNReal.ofReal (Real.exp ((β*pT m n t + 2)*L^2 - L^2))
  have hv : volume (Local.square 0 L) ≠ ⊤ := by rw [volume_square _ hl'.le]; finiteness
  have h1 : poissonInt (Local.square 0 L) (fun _ _ => W * 1) = W := by
    rw [poissonInt_const_mul (show W ≠ ⊤ from ENNReal.ofReal_ne_top) (fun _ _ => 1),
      poissonInt_one hv, mul_one]
  refine le_trans ?_ h1.le
  refine poissonInt_mono_ae (measurableSet_square 0 L) fun N => ?_
  filter_upwards [Local.ae_injective N] with x hi hx
  let y := scale (Gen.spacing m n / ell m n t) x
  have hy : Function.Injective y := fun _ _ e => hi
    (smul_right_injective Plane (div_pos ha hl).ne' e)
  let D := (defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x)).toReal
  have h2 : D ≤ H * (ε^2)⁻¹ * Gen.excess m n y :=
    (count_tuple hi).trans (hk R ε hR hε hε' N y hy)
  have h3 : (b/H * ε^2) * D ≤ A * Gen.excess m n y := by
    have h4 : 0 ≤ Gen.excess m n y :=
      nonneg_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans h2) (by positivity)
    apply (mul_le_mul_of_nonneg_left h2 (show 0 ≤ b/H * ε^2 by positivity)).trans
    rw [show b/H * ε^2 * (H * (ε^2)⁻¹ * Gen.excess m n y) = b * Gen.excess m n y by field_simp]
    exact mul_le_mul_of_nonneg_right hA h4
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (hL hi hx)) hβ.le
  rw [mul_add β (_ - _), ← mul_assoc β (_ + _) _, mul_add β (pT _ _ _), mul_inv_cancel₀ hβ.ne'] at h4
  rw [mul_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold D at h4
  linarith

lemma ratio_limit (a : ℝ) : Tendsto (fun L : ℝ => (L-a)/L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => 1-a*L⁻¹) atTop (𝓝 (1-a*0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  field_simp

theorem defect_pressure (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₂) (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 1 < t → muT m n t ≤ μ₂ →
      ∀ β : ℝ, 1 ≤ β → ∀ P : Measure Config, IsGibbs m n β (muT m n t) P →
      ∀ ε : ℝ, 0 < ε → ε ≤ Gen.spacing m n / 4 →
      β * (a * ε^2) * (defectDensity m n (ell m n t) R ε P).toReal +
        β * pressure m n β (muT m n t) ≤ β * pT m n t + 2 := by
  obtain ⟨a, ha, h⟩ := reward hn hm hμ hR
  refine ⟨a, ha, fun t ht hμt β hβ P hP ε hε hε' => ?_⟩
  have hb : 0 < β := by linarith
  have hs := Gen.spacing_pos hn hm
  have hl := ell_pos hn hm (show 0 < t by linarith)
  let d := R * ell m n t / Gen.spacing m n + 1
  let D := (defectDensity m n (ell m n t) R ε P).toReal
  let μ := muT m n t
  obtain ⟨K, _, hK⟩ := defect_square hn hm (abs_nonneg μ)
  have hp : Tendsto (fun L : ℝ => lX m n β μ (L-3)/L^2) atTop (𝓝 (β*pressure m n β μ)) := by
    have h1 := (((GB.lX_rate hn hm hb μ).comp
      (tendsto_atTop_add_const_right _ (-3) tendsto_id)).const_mul β).mul ((ratio_limit 3).pow 2)
    rw [one_pow, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with L hL
    simp only [Function.comp_apply, id, ← sub_eq_add_neg]
    have : 0 < L-3 := by linarith
    field_simp
  have h1 := (((ratio_limit (2*d)).pow 2).const_mul (β * (a*ε^2) * D)).add hp
  have h2 := ((GB.attr_rate hn).const_mul (β*K)).const_add (β*pT m n t+2)
  rw [one_pow, mul_one] at h1
  rw [mul_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [h t ht hμt β hb ε hε hε', eventually_ge_atTop (2*d),
    eventually_gt_atTop (0:ℝ)] with L hL hLd hL0
  have ht' : R * ell m n t / Gen.spacing m n < d := by unfold d; linarith
  have hi := hK hβ (le_refl |μ|) hP hl hR (by positivity : 0 < a * ε^2) ht' hLd hL
  unfold D
  convert div_le_div_of_nonneg_right hi (sq_nonneg L) using 1 <;> field_simp

end LJ.Exp.Six
