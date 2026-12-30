import LJExp.Atlas.Stress
import LJExp.Atlas.Covariance

/-! # Simultaneous energy and force comparison on one pair

The test of the derivative is a physical displacement increment.
The unpaired intrinsic force acting on the frame change is kept
separate and will be centred by the covariance estimate.
-/

open Set
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration

variable {f g : Plane → ℝ} {D ε B r θ w : ℝ} {x e h : Plane}

def unitCost (D ε : ℝ) := 100 * D + 100 * (D^2 / ε)

lemma unitCost_pos (hd : 0 < D) (he : 0 < ε) : 0 < unitCost D ε := by
  unfold unitCost; positivity

lemma test_young (he : 0 < ε) (hw : 0 ≤ w) (D a b : ℝ) :
    D*w*a*b ≤ D^2/ε*w*a^2 + ε*w*b^2 := by
  apply le_of_mul_le_mul_left _ he
  rw [mul_add,← mul_assoc ε (D^2/ε*w),← mul_assoc ε (D^2/ε),mul_div_cancel₀ _ he.ne']
  linarith only [mul_nonneg hw (sq_nonneg (D*a-ε*b)),mul_nonneg hw (sq_nonneg (D*a+ε*b))]

lemma close_error (hd : 0 < D) (he : 0 < ε) (hw : 0 ≤ w) (_hr : 0 ≤ r)
    (hs : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ D*w)
    (hc : Control (g-f) (D*w*r)) {l : ℝ}
    (hl : |g x-f x-l| ≤ 2*D*w*r^2*‖x‖^2) :
    f x-g (x+e) + (fderiv ℝ f x h - fderiv ℝ g (x+e) h) + l + fderiv ℝ f x e ≤
      unitCost D ε*w*(r^2*‖x‖^2+‖e‖^2) + ε*w*‖h‖^2 := by
  have hs' := hs.differentiable (by norm_num) x
  have hg' := hg.differentiable (by norm_num) x
  have hb := mul_nonneg hd.le hw
  have he₁ (a : Plane) : |fderiv ℝ g x a-fderiv ℝ f x a| ≤ D*w*r*‖x‖*‖a‖ := by
    have l := force_change (hg'.sub hs') hc a
    rwa [fderiv_sub hg' hs',sub_apply] at l
  have he₂ := force_taylor hg hb hh x (x+e)
  rw [add_sub_cancel_left] at he₂
  have he₃ := (fderiv ℝ g (x+e)-fderiv ℝ g x).le_of_opNorm_le
    (force_lip hg hb hh x (x+e)) h
  rw [Real.norm_eq_abs,sub_apply,add_sub_cancel_left] at he₃
  have h₀ : 0 ≤ D*w := by positivity
  have h₁ := mul_nonneg h₀ (sq_nonneg (r*‖x‖-‖e‖))
  have h₂ := test_young (half_pos he) hw D (r*‖x‖) ‖h‖
  have h₃ := test_young (half_pos he) hw D ‖e‖ ‖h‖
  have h₄ : 0 ≤ D*w*(r^2*‖x‖^2+‖e‖^2) := by positivity
  have h₅ : 0 ≤ D^2/ε*w*(r^2*‖x‖^2+‖e‖^2) := by positivity
  have h₆ : 0 ≤ D*w*‖e‖^2 := by positivity
  have h₇ : 0 ≤ D*w*r^2*‖x‖^2 := by positivity
  unfold unitCost
  rw [show D^2/(ε/2) = 2*(D^2/ε) by ring] at h₂ h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,(abs_le.mp hl).1,(abs_le.mp he₂).1,
    (abs_le.mp he₃).1,(abs_le.mp (he₁ e)).1,(abs_le.mp (he₁ h)).1]

lemma far_error (hd : 0 < D) (he : 0 < ε) (hw : 0 ≤ w) (hr : 1/2 ≤ r)
    (hf : |f x| ≤ D*w*‖x‖^2) (hg : |g (x+e)| ≤ D*w*‖x+e‖^2)
    (hf' : ‖fderiv ℝ f x‖ ≤ D*w*‖x‖) (hg' : ‖fderiv ℝ g (x+e)‖ ≤ D*w*‖x+e‖)
    {l : ℝ} (hl : |l| ≤ D*w*r*‖x‖^2) :
    f x-g (x+e) + (fderiv ℝ f x h - fderiv ℝ g (x+e) h) + l + fderiv ℝ f x e ≤
      unitCost D ε*w*(r^2*‖x‖^2+‖e‖^2) + ε*w*‖h‖^2 := by
  have h₁ (a : Plane) := (fderiv ℝ f x).le_of_opNorm_le hf' a
  have h₂ := (fderiv ℝ g (x+e)).le_of_opNorm_le hg' h
  simp only [Real.norm_eq_abs] at h₁ h₂
  have h₃ := test_young (half_pos he) hw D ‖x‖ ‖h‖
  have h₄ := test_young (half_pos he) hw D ‖x+e‖ ‖h‖
  rw [show D^2/(ε/2) = 2*(D^2/ε) by ring] at h₃ h₄
  have hu : ‖x+e‖^2 ≤ 2*(‖x‖^2+‖e‖^2) := by
    simpa only [sub_neg_eq_add,norm_neg] using norm_sq_sub_le x (-e)
  have hv : ‖x‖^2 ≤ 4*r^2*‖x‖^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1 ≤ 4*r^2))
  have hb : r*‖x‖^2 ≤ 2*r^2*‖x‖^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hs : ‖x‖*‖e‖ ≤ ‖x‖^2+‖e‖^2 := by nlinarith [sq_nonneg (‖x‖-‖e‖)]
  have hd' : 0 ≤ D^2/ε*w := by positivity
  have hd₀ : 0 ≤ D*w := by positivity
  have he' : 0 ≤ D^2/ε*w*(r^2*‖x‖^2+‖e‖^2) := by positivity
  have h₅ : 0 ≤ D*w*(r^2*‖x‖^2+‖e‖^2) := by positivity
  unfold unitCost
  linarith only [h₃,h₄,he',h₅,(abs_le.mp hf).2,(abs_le.mp hg).1,(abs_le.mp hl).2,
    (abs_le.mp (h₁ h)).2,(abs_le.mp (h₁ e)).2,(abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_left hu hd₀,mul_le_mul_of_nonneg_left hv hd₀,
    mul_le_mul_of_nonneg_left hb hd₀,mul_le_mul_of_nonneg_left hs hd₀,
    mul_le_mul_of_nonneg_left hu hd',mul_le_mul_of_nonneg_left hv hd',
    mul_nonneg hd' (sq_nonneg ‖e‖),mul_nonneg hd₀ (sq_nonneg ‖e‖)]

lemma unpaired_error (he : 0 < ε) (hw : 0 ≤ w)
    (hg : |g x| ≤ D*w*‖x‖^2) (hg' : ‖fderiv ℝ g x‖ ≤ D*w*‖x‖) (h : Plane) :
    -g x - fderiv ℝ g x h ≤ (D+D^2/ε)*w*‖x‖^2 + ε*w*‖h‖^2 := by
  have h₁ := (fderiv ℝ g x).le_of_opNorm_le hg' h
  rw [Real.norm_eq_abs] at h₁
  linarith only [(abs_le.mp hg).1,(abs_le.mp h₁).1,test_young he hw D ‖x‖ ‖h‖]

end LJ.Exp.Atlas
