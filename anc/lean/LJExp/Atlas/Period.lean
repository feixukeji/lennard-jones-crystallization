import LJExp.Atlas.Class
import LJExp.Deformation.Finite.Cost

/-! # A period and error budget for matched particle counts -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Pinned Comparison
open LJ.Exp.Vibration (mass mass_pos)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp α L a : ℝ} {χ : ℝ → ℝ}

def index (L : ℝ) := ⌈L⌉₊ ^ 6
def logPrice := 3 * (7 + Real.log 200)

lemma logPrice_pos : 0 < logPrice := by
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)
  unfold logPrice; positivity

lemma period_le (hL : 1 ≤ L) :
    L ≤ period (index L) ∧ L^2*Vibration.rate (index L) ≤ 1 ∧
    H (period (index L)) ≤ logPrice*Real.log (2*L) := by
  let B := ⌈L⌉₊
  have hB : L ≤ B := Nat.le_ceil _
  have hB' : 1 ≤ B := by exact_mod_cast hL.trans hB
  have hB₁ : 0 < (B:ℝ) := one_pos.trans_le (hL.trans hB)
  obtain ⟨he,hr,hh⟩ := Piece.period_bounds B hB'
  rw [side_eq] at he
  refine ⟨hB.trans (by change (B:ℝ) ≤ period (B^6); linarith),?_,hh.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hB 2)
      (Vibration.rate_pos _).le).trans hr
  have hlog : 1/2 ≤ Real.log (2*L) := by
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (1:ℝ)/2 > 0)
    rw [one_div,Real.log_inv] at h₁
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*L by linarith)]
  have hu : (B:ℝ) ≤ 2*L := (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le.trans (by linarith)
  have ht : H B ≤ 3*Real.log (2*L) := by unfold H; linarith [Real.log_le_log hB₁ hu]
  exact (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 7+Real.log 200 by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 200)])).trans_eq
      (by unfold logPrice; ring)

lemma index_tendsto : Tendsto index atTop atTop :=
  (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp tendsto_nat_ceil_atTop

lemma period_room (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ ℓ, a ≤ ℓ → 20*(4*L/ℓ) ≤ period (index L) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (80/a)] with L hL h ℓ hl
  have hl' := ha.trans_le hl
  have h₁ : 80 ≤ L*ℓ := ((div_le_iff₀ ha).mp h).trans
    (mul_le_mul_of_nonneg_left hl (by linarith))
  have h₂ : L^2 ≤ (period (index L):ℝ) := by
    have e : L^2 ≤ (⌈L⌉₊:ℝ)^6 :=
      (pow_le_pow_left₀ (by linarith : 0 ≤ L) (Nat.le_ceil _) 2).trans
        (pow_le_pow_right₀ (hL.trans (Nat.le_ceil _)) (by decide))
    unfold period index
    push_cast; linarith only [e,sq_nonneg L]
  refine le_trans ?_ h₂
  rw [← mul_div_assoc,div_le_iff₀ hl']
  linarith only [mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hL)]

lemma no_pin (h : f.Facts d p) (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z)
    (hp : ¬∃ i, anchors e i) (χ : ℝ → ℝ) (κ : ℝ) :
    f.l = 0 ∧ f.keptTilt d p χ κ (Subtype.val ∘ e) 0 = 1 := by
  have he : IsEmpty (Fin M) := ⟨fun i => by
    let _ : Nonempty (Fin M) := ⟨i⟩
    obtain ⟨j,hj⟩ := Labels.bad_exists (le_refl (1/50:ℝ)) (coordinates e)
    exact hj ((kept_buffer h hz e).center (fun hx => hp ⟨j,hx⟩))⟩
  have hi : IsEmpty f.I := ⟨fun i => hp (kept_anchor h hz e i)⟩
  refine ⟨Fintype.card_eq_zero,?_⟩
  rw [Fiber.keptTilt,Measure.volume_pi_eq_dirac 0]
  simp [vibrationEnergy]

def population (m n tp : ℝ) := rT m n tp * (1+collar m n)^2

lemma population_pos (hn : 2 < n) (hm : n < m) (htp : 1 < tp) : 0 < population m n tp := by
  have := rT_pos hn hm (one_pos.trans htp)
  have := collar_pos m n
  unfold population; positivity

def finalPrice (C D P : ℝ) := 2*C+(2*C+1)*logPrice+P*D+10000*C*P*logPrice

lemma finalPrice_pos {C D P : ℝ} (hc : 0 < C) (hd : 0 < D) (hp : 0 < P) :
    0 < finalPrice C D P := by
  have := logPrice_pos; unfold finalPrice; positivity

lemma absorb {C D P E σ X g F k l S : ℝ} (hL : 1 ≤ L)
    (hc : 0 < C) (hd : 0 < D) (hp : 0 < P) (hσ : σ ∈ Icc 0 C)
    (hX : X ≤ k) (hk : k ≤ S) (hS : 0 ≤ S) (hl : 0 ≤ l) (he : l ≤ P*L^2)
    (hF : |g-F| ≤ D*Vibration.rate (index L)) (hE : E ≤ C*S*H (period (index L))) :
    let j := period (index L)
    l*g+σ*X+C*(S+mass j/2*l)*H j+E ≤
      l*F+finalPrice C D P*Real.log (2*L)*S+finalPrice C D P*L^(2-(1:ℝ)) := by
  intro j
  obtain ⟨hj,hr,hh⟩ := period_le hL
  have hj' : 0 < (j:ℝ) := one_pos.trans_le (hL.trans hj)
  have hm : mass j/2*l ≤ 5000*P := by
    unfold Vibration.mass
    rw [div_right_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hL) hj 2) hp.le
    change P*L^2 ≤ P*(j:ℝ)^2 at h₀
    linarith only [h₀,he]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hF).2 hl
  have h₂ := (mul_le_mul_of_nonneg_right he (Vibration.rate_pos _).le).trans
    (by linarith only [mul_le_mul_of_nonneg_left hr hp.le] :
      P*L^2*Vibration.rate (index L) ≤ P)
  have h₃ : σ*X ≤ C*S := (mul_le_mul_of_nonneg_left (hX.trans hk) hσ.1).trans
    (mul_le_mul_of_nonneg_right hσ.2 hS)
  have h₄ : 1/2 ≤ Real.log (2*L) := by
    have h₀ := Real.log_le_sub_one_of_pos (by norm_num : (1:ℝ)/2 > 0)
    rw [one_div,Real.log_inv] at h₀
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*L by linarith)]
  have h₅ := logPrice_pos
  have h₆ : 0 ≤ H j := zero_le_one.trans (H_one _)
  have hu : Real.log (2*L) ≤ 2*L := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*L)]
  have h₇ : H j ≤ logPrice*(2*L) := hh.trans (mul_le_mul_of_nonneg_left hu h₅.le)
  have h₈ := mul_le_mul hm h₇ h₆ (by positivity)
  have h₉ : 0 ≤ Real.log (2*L)*S := mul_nonneg (by linarith) hS
  change H j ≤ _ at hh
  change E ≤ C*S*H j at hE
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  unfold finalPrice
  linarith only [hE,h₁,h₃,mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hc.le hS),mul_le_mul_of_nonneg_left h₈ hc.le,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le hS),mul_le_mul_of_nonneg_left hL (mul_pos hp hd).le,
    mul_nonneg (show 0 ≤ logPrice+P*D+10000*C*P*logPrice by positivity) h₉,
    show 0 ≤ (2*C+(2*C+1)*logPrice)*L by positivity]

end LJ.Exp.Atlas
