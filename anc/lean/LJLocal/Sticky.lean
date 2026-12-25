import LJ.Gen.Conc
import LJ.Gen.Schwartz
import LJLocal.StatementSticky
import LJLocal.GenMin

/-! # The sticky disc limit: proofs -/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform SchwartzMap

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (b_pos)

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

lemma norm_pair : (pair hn hm).Norm (spacing m n ^ 2) := by
  have ha := spacing_pos hn hm
  have h : ∀ k : ℝ, (spacing m n ^ 2) ^ (-(k / 2)) = spacing m n ^ (-k) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1; push_cast; ring
  have hd : m - n ≠ 0 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · change n * spacing m n ^ (-m) / (m - n) =
      n / 2 * (spacing m n ^ 2) ^ (-(m / 2)) / (m / 2 - n / 2)
    rw [h]; field_simp
  · change m * spacing m n ^ (-n) / (m - n) =
      m / 2 * (spacing m n ^ 2) ^ (-(n / 2)) / (m / 2 - n / 2)
    rw [h]; field_simp

end

/-! ### The proposition -/

/-- The data of the limit. -/
theorem sticky_aux : ∃ (HR : 𝓢(Plane, ℝ)) (H : ℝ → ℝ → Plane → ℝ), IsStickyMinorant HR ∧
    (∀ m n : ℝ, 2 < n → n < m → IsSharpMinorant m n (H m n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ, ∀ m n : ℝ, n₀ ≤ n → n < m →
      ∀ x : Plane, |H m n (spacing m n • x) - HR x| ≤ ε) ∧ StickyContacts := by
  classical
  obtain ⟨P, Q, C, F⟩ := exists_isFam
  obtain ⟨p, q, hI, hp, hq⟩ := exists_limit
  obtain ⟨HR, hHR⟩ := limit_schwartz p q
  set M := mkPair 0 p q with hM
  obtain ⟨g0, f0⟩ := limit_origin hI
  have f1 : M.f 1 = -1 := limit_one hI
  have hg : ∀ y, 0 ≤ y → 0 ≤ M.g y := fun y hy => limit_g_nonneg F hI hp hq hy
  have hf : ∀ s, 1 ≤ s → M.f s ≤ 0 := fun s hs => limit_nonpos F hI hp hq hs
  have e : (fun x : Plane => (HR x : ℂ)) = fun x => (IsRad.fn M.f 1 x : ℂ) := by
    funext x; rw [hHR]; unfold IsRad.fn; rw [one_pow, div_one]
  refine ⟨HR, fun m n => if h : 2 < n ∧ n < m then
      IsRad.fn ((pair h.1 h.2).weight.H Q) (spacing m n) else 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x y hxy => by rw [hHR, hHR, hxy], fun ξ => ?_, ?_, ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [e, M.isRad.fourier_fn one_pos]
      exact ⟨_, mul_nonneg (by have := b_pos; positivity)
        (hg _ (by have := b_pos; positivity)), rfl⟩
    · rw [e, M.isRad.fourier_fn one_pos, norm_zero, zero_pow two_ne_zero, mul_zero, g0, mul_zero,
        Complex.ofReal_zero]
    · rw [hHR, norm_zero, zero_pow two_ne_zero, f0]
    · rw [hHR]; exact hf _ (one_le_pow₀ hx)
    · rw [hHR, hx, one_pow, f1]
  · intro m n hn hm
    dsimp only
    rw [dif_pos ⟨hn, hm⟩]
    exact isSharpMinorant hn hm F
  · intro ε hε
    obtain ⟨q0, h0⟩ := minorant_tendsto F hI hp hq hε
    refine ⟨max (2 * q0) 3, fun m n hmn hm x => ?_⟩
    have hn : 2 < n := by linarith [(le_max_right (2 * q0) 3).trans hmn]
    have ha := spacing_pos hn hm
    dsimp only
    rw [dif_pos ⟨hn, hm⟩, hHR]
    have h1 : IsRad.fn ((pair hn hm).weight.H Q) (spacing m n) (spacing m n • x) =
        (pair hn hm).weight.H Q (‖x‖ ^ 2) := by
      unfold IsRad.fn
      rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    rw [h1]
    refine h0 (pair hn hm) _ (norm_pair hn hm) ?_ _ (sq_nonneg _)
    change q0 ≤ n / 2
    linarith [(le_max_left (2 * q0) 3).trans hmn]
  · intro N hN x hx
    exact contacts_lt M hg f0 f1 hf hN x hx

theorem stickyMinorant : StickyMinorant :=
  let ⟨HR, H, h1, h2, h3, _⟩ := sticky_aux
  ⟨HR, H, h1, h2, h3⟩

theorem stickyContacts : StickyContacts :=
  let ⟨_, _, _, _, _, h4⟩ := sticky_aux
  h4

/-! ### The limits of the potential, the spacing and the energy -/

lemma V_split {m n r : ℝ} (hr : 0 < r) :
    V m n r = r ^ (-n) * (n * r ^ (-(m - n)) - m) / (m - n) := by
  unfold V
  have : r ^ (-m) = r ^ (-n) * r ^ (-(m - n)) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  rw [this]; ring

lemma V_lower {m n r : ℝ} (hr : 0 < r) (hn : 0 < n) (hm : n < m) :
    r ^ (-n) * (n * -Real.log r - 1) ≤ V m n r := by
  have hd : 0 < m - n := by linarith
  rw [V_split hr, le_div_iff₀ hd, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  have h1 : 1 + (m - n) * -Real.log r ≤ r ^ (-(m - n)) := by
    rw [Real.rpow_def_of_pos hr]
    have := Real.add_one_le_exp (Real.log r * -(m - n))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  linarith

lemma V_upper {m n r : ℝ} (hr : 1 ≤ r) (hn : 0 < n) (hm : n < m) : V m n r ≤ 0 := by
  have hd : 0 < m - n := by linarith
  have hr0 : 0 < r := by linarith
  rw [V_split hr0]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
  refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr0.le _) ?_
  have h1 : r ^ (-(m - n)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  nlinarith

theorem stickyLimit : StickyLimit := by
  refine ⟨fun r r0 r1 K => ?_, fun m n hm => ?_, fun r r1 ε hε => ?_, fun ε hε => ?_⟩
  · have hl : 0 < -Real.log r := neg_pos.mpr (Real.log_neg r0 r1)
    refine ⟨max 1 ((|K| + 1) / -Real.log r), fun m n hn hm => ?_⟩
    have hn1 := (le_max_left _ _).trans hn
    have h1 := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hl] at h1
    refine le_trans ?_ (V_lower r0 (by linarith) hm)
    have h2 : 1 ≤ r ^ (-n) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos r0 r1.le (by linarith)
    have h3 := le_abs_self K
    have h4 := abs_nonneg K
    nlinarith
  · unfold V
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, div_eq_iff (by linarith)]; ring
  · have hl : 0 < Real.log r := Real.log_pos r1
    obtain ⟨E, hE, h⟩ := exp_le_decay hl 2
    set L := Real.log r with hL
    refine ⟨max 1 (E * (L + 1) / ε), fun m n hn hm => ?_⟩
    have hn1 := (le_max_left _ _).trans hn
    have h1 := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hε] at h1
    have r0 : 0 < r := by linarith
    rw [abs_of_nonpos (V_upper r1.le (by linarith) hm)]
    have h2 := V_lower r0 (by linarith : 0 < n) hm
    have h3 : r ^ (-n) ≤ E / (1 + n) ^ 2 := by
      rw [Real.rpow_def_of_pos r0]
      have := h n (by linarith)
      rwa [show -L * n = L * -n by ring] at this
    have h4 : r ^ (-n) * (n * L + 1) ≤ ε := by
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h5 : n * L + 1 ≤ (L + 1) * (1 + n) := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hE
      have h7 : E * (L + 1) * (1 + n) ≤ n * ε * (1 + n) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h8 : n * ε * (1 + n) ≤ ε * (1 + n) ^ 2 := by
        have : 0 ≤ ε * (1 + n) := by positivity
        nlinarith
      linarith
    linarith
  · obtain ⟨HR, H, h1, h2, h3, -⟩ := sticky_aux
    obtain ⟨n1, h4⟩ := h3 ε hε
    set ρ := max (1 / 2) (1 - ε) with hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt (by norm_num) (by linarith)
    have hlog : 0 < Real.log ρ⁻¹ := Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)
    obtain ⟨q1, h5⟩ := eventually_atTop.mp (tendsto_q_Sl.eventually (gt_mem_nhds hlog))
    refine ⟨max (max n1 (2 * q1)) 6, fun m n hmn hm => ?_⟩
    have a1 : 6 ≤ n := (le_max_right _ _).trans hmn
    have a2 : n1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hmn
    have a3 : 2 * q1 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hmn
    have hn : 2 < n := by linarith
    have ha := spacing_pos hn hm
    have hN := norm_pair hn hm
    have hq3 : 3 ≤ (pair hn hm).q := by change 3 ≤ n / 2; linarith
    constructor
    · have b1 := (pair hn hm).t_le_one hN hq3
      have hS : Sl (pair hn hm).q ≤ Real.log ρ⁻¹ := by
        have b3 := h5 (pair hn hm).q (by change q1 ≤ n / 2; linarith)
        have b4 := (Sl_bound hq3).2.1
        nlinarith
      have b2 := (pair hn hm).t_ge_gen hN hq3 hρ0 hS
      have b5 : spacing m n ≤ 1 := by nlinarith
      have b6 : 1 - ε ≤ ρ := le_max_right _ _
      rw [abs_le]
      constructor <;> nlinarith
    · have b1 := h4 m n a2 hm 0
      rw [smul_zero, (h2 m n hn hm).2.2.1, h1.zero] at b1
      rw [abs_le] at b1 ⊢
      constructor <;> linarith [b1.1, b1.2]

end LJ.Gen
