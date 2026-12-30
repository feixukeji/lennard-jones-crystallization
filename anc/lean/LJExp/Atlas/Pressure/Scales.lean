import LJExp.Atlas.Pressure.LocalMoments

/-! # The two choices of the centering and of the Young parameter -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Site → Plane}
  {A N M L : ℕ} {B C D c σ n t : ℝ}

def centeredCost (B C D c n : ℝ) :=
  (100*B*C*D + 40*(2*B*weightSum n + 2*(2*B*D)))/c

lemma centeredCost_pos (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hc : 0 < c) (n : ℝ) :
    0 < centeredCost B C D c n := by
  have := weightSum_nonneg n
  unfold centeredCost
  positivity

def rawCost (B C D c n : ℝ) := (1+c⁻¹)*(200*B^2*C*D^2 + 2*B*weightSum n)

lemma rawCost_pos (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hc : 0 < c) (n : ℝ) :
    0 < rawCost B C D c n := by
  have := weightSum_nonneg n
  unfold rawCost
  positivity

variable (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hc : 0 < c) (ht : 0 < t)
  (hN : 1 ≤ N) (hL : A+1+2*N ≤ L)
  (hl : loss n (cut M \ cut N) ≤ D/((N:ℝ)^2*(N:ℝ)^σ))
  (hi : ∀ {r E b : ℝ}, 0 < r → 0 ≤ E →
    2*B*loss n (cut M \ cut N)*r ≤ t+E/(N:ℝ)^2 →
    (b = 0 ∨ b * (∑ i, weights L A N i) = 1) →
    ∃ H, Mean μ H (100*B*C*loss n (cut M \ cut N)*(L:ℝ)^2/r) ∧
      ∀ x, let Z := shift L A N b (W x)
           c * G (Gap.box A) (W x) + 2*t*sq (Gap.box A) Z ≤ H x +
             (2*B*weightSum n+2*E)/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) Z)

include hB hC hD hc ht hN hl hi

include hL in
lemma centered_step (hs : 0 < σ) (hA : L ≤ 4*A) :
    let P := centeredCost B C D c n
    ∃ H, Mean μ H (P*(L:ℝ)^2/(N:ℝ)^2) ∧
      ∀ x, G (Gap.box A) (W x) ≤ H x + P/(N:ℝ)^2 * fluct (A+1+2*N) L (W x) := by
  intro P
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have he := hl.trans (div_le_div_of_nonneg_left hD.le (by positivity)
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hn hs.le)))
  have ha : 2*B*loss n (cut M \ cut N)*1 ≤ t+(2*B*D)/(N:ℝ)^2 := by
    rw [mul_one,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_add_of_nonneg_left ht.le)
  have hp : 0 < ∑ i, weights L A N i :=
    lt_of_lt_of_le (by positivity) (weights_ge hN (by omega))
  obtain ⟨H,hH,h⟩ := hi one_pos (by positivity) ha (Or.inr (inv_mul_cancel₀ hp.ne'))
  have hw := weightSum_nonneg n
  let Q := 2*B*weightSum n + 2*(2*B*D)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have h₁ : 100*B*C*D ≤ P*c := by
    unfold P centeredCost; rw [div_mul_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : 40*Q ≤ P*c := by
    unfold P centeredCost; rw [div_mul_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨_,(hH.mul (inv_pos.mpr hc).le).mono ?_,fun x => ?_⟩
  · rw [div_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg _)) (inv_pos.mpr hc).le).trans ?_
    exact (show _ = 100*B*C*D*((L:ℝ)^2/(N:ℝ)^2/c) by ring).trans_le
      ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by field_simp))
  let Z := shift L A N (∑ i, weights L A N i)⁻¹ (W x)
  have hz : sq (Gap.box (A+1+2*N)) Z ≤ 40*fluct (A+1+2*N) L (W x) :=
    shift_bound hN hL hA _ _
  have h₃ : 0 ≤ fluct (A+1+2*N) L (W x) := sq_nn _ _
  have h₄ := (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*t)
    (sq_nn (Gap.box A) Z))).trans (h x)
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  refine h₄.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hz
    (show 0 ≤ Q/(N:ℝ)^2 by positivity)).trans ?_))
  exact (show _ = 40*Q*(fluct (A+1+2*N) L (W x)/(N:ℝ)^2) by ring).trans_le
    ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring))

lemma raw_step :
    let P := rawCost B C D c n
    ∃ H, Mean μ H (P*(L:ℝ)^2/(t*((N:ℝ)^2*(N:ℝ)^σ)^2)) ∧
      ∀ x, G (Gap.box A) (W x) + t*sq (Gap.box A) (W x) ≤
        H x + P/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) (W x) := by
  intro P
  let u := (N:ℝ)^2*(N:ℝ)^σ
  let r := t*u/(2*B*D)
  have hu : 0 < u := by unfold u; positivity
  have hr : 0 < r := by unfold r; positivity
  have he : 2*B*loss n (cut M \ cut N)*r ≤ t+0/(N:ℝ)^2 := by
    rw [zero_div,add_zero]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hr.le).trans_eq ?_
    change 2*B*(D/u)*r = t
    unfold r
    field_simp
  obtain ⟨H,hH,h⟩ := hi hr le_rfl he (Or.inl (rfl : (0:ℝ) = 0))
  let a := 1+c⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hw := weightSum_nonneg n
  have h₁ : a*(200*B^2*C*D^2) ≤ P :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le
  have h₂ : a*(2*B*weightSum n) ≤ P :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) ha.le
  refine ⟨_,(hH.mul ha.le).mono ?_,fun x => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (sq_nonneg _)) hr.le) ha.le).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (sq_nonneg _)) (by positivity))
    change a*(100*B*C*(D/u)*(L:ℝ)^2/r) ≤ _/(t*u^2)
    unfold r
    exact le_of_eq (by field_simp; ring)
  have hx := h x
  have hz : shift L A N 0 (W x) = W x := by funext i; simp [shift,origin]
  simp only [hz,mul_zero,add_zero] at hx
  have hg : 1 ≤ a*c := by
    unfold a; rw [add_mul,one_mul,inv_mul_cancel₀ hc.ne']; exact le_add_of_nonneg_left hc.le
  have ht' : t ≤ a*(2*t) := by unfold a; nlinarith [mul_pos (inv_pos.mpr hc) ht]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hx ha.le).trans ?_)
  · rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left (G_nn _ _) hg)
      (mul_le_mul_of_nonneg_right ht' (sq_nn _ _))
  rw [mul_add,← mul_assoc,← mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₂ (sq_nonneg _)) (sq_nn _ _))

end LJ.Exp.Atlas.Pressure
