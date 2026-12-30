import LJExp.Atlas.Selection
import LJExp.Second

/-! # A one-sided expansion for large inverse powers

The estimate is summed at fixed lattice offset before summing in the
offset. Invalid offsets contribute zero on the left. Their affine
approximation plus the quadratic error is nonnegative everywhere.
-/

open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace LJ.Exp.Finite.Exact
open Atlas Deformation Deformation.Gap
open Vibration (rad_pos rad_one)
open Labels (Flag Stars)

variable {p q : ℝ} {I : Type} [Fintype I] {y : I → Plane} {K P : I → Prop}

lemma power_linear (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∀ a : ℝ, (a = 0 ∨ (1/5 ≤ ‖1+z‖ ∧ a = ‖1+z‖^(-p))) →
      a ≤ 1-p*z.re + C*‖z‖^2 := by
  obtain ⟨D,hD,hd⟩ := taylor_rpow hp
  let G := (1/5:ℝ)^(-p)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨D+p^2+4*G,by positivity,?_⟩
  intro z a h
  have h₁ : 0 ≤ 1-p*z.re+p^2*‖z‖^2 := by
    nlinarith [sq_nonneg (p*‖z‖-1),mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hp.le,
      mul_nonneg hp.le (norm_nonneg z)]
  rcases h with rfl|⟨hz,rfl⟩
  · linarith only [h₁,show 0 ≤ (D+4*G)*‖z‖^2 by positivity]
  by_cases h : ‖z‖ ≤ 1/2
  · have he := abs_norm_sub_norm_le (1+z) (1:ℂ)
    rw [add_sub_cancel_left,norm_one] at he
    have h₂ := he.trans h
    rw [abs_le] at h₂
    have h₃ := (abs_le.mp (hd ‖1+z‖ (by linarith) (by linarith))).2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at h₄
    have h₅ := Complex.re_le_norm (1+z)
    rw [Complex.add_re,Complex.one_re] at h₅
    linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hD.le,mul_le_mul_of_nonneg_left h₅ hp.le,
      show 0 ≤ (p^2+4*G)*‖z‖^2 by positivity]
  have h₂ : ‖1+z‖^(-p) ≤ G := Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by linarith)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2) hG.le,
    mul_nonneg hD.le (sq_nonneg ‖z‖)]

def directed (p : ℝ) (y : I → Plane) (i j : I) := length y i j ^ (-p)

def sumPower (p : ℝ) (y : I → Plane) := ∑ i, ∑ j, directed p y i j

variable (s : Stars P q y) (hpins : ∀ i, ¬ K i → ¬ P i)

def delta (z : Flag I) (v : NZ) :=
  shiftError s z (path v.1) / coord v.1

lemma coord_len (v : NZ) : ‖coord v.val‖ = Vibration.rad v := Six.norm_toC _

omit [Fintype I] in
lemma delta_len (z : Flag I) (v : NZ) :
    ‖1+delta s z v‖ = length y z.1 (target s z v) / Vibration.rad v := by
  have hv := norm_ne_zero_iff.mp (show ‖coord v.val‖ ≠ 0 by rw [coord_len]; exact (rad_pos v).ne')
  rw [delta,shiftError,path_end,← div_self hv,← add_div,add_sub_cancel,norm_div,coord_len,vector_norm]
  rfl

include hpins in
lemma delta_sq (v : NZ) :
    ∑ z, ‖delta s z v‖^2 ≤ 16*Vibration.rad v^2*budget K q y := by
  simp only [delta,norm_div,coord_len,div_pow,← sum_div]
  rw [div_le_iff₀ (sq_pos_of_pos (rad_pos v))]
  have h := (shift_l2 s hpins (path v.1)).mono (sq_nonneg _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Intrinsic.path_length v.1) 2) (budget_nn _ _ _)
  exact le_trans h (by unfold Vibration.rad; exact le_of_eq (by ring))

include hpins in
lemma delta_sum (v : NZ) :
    dilation s - ∑ z, (delta s z v).re ≤ 8*Vibration.rad v^2*budget K q y := by
  have hv := norm_ne_zero_iff.mp (show ‖coord v.val‖ ≠ 0 by rw [coord_len]; exact (rad_pos v).ne')
  have h := shift_sum s hpins (path v.1)
  rw [path_end] at h
  have h₁ : ‖(∑ z, delta s z v)-↑(dilation s)‖ ≤ 8*Vibration.rad v^2*budget K q y := by
    unfold delta
    rw [← sum_div,div_sub' hv,norm_div,coord_len,div_le_iff₀ (rad_pos v)]
    exact h.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Intrinsic.path_length v.1) 3) (budget_nn _ _ _)).trans_eq
      (by unfold Vibration.rad; ring))
  have h₂ := (Complex.abs_re_le_norm _).trans h₁
  rw [Complex.sub_re,Complex.ofReal_re,Complex.re_sum] at h₂
  linarith only [(abs_le.mp h₂).1]

def selected (K : I → Prop) (p : ℝ) (z : Flag I) (v : NZ) :=
  if valid K y z.1 v then directed p y z.1 (target s z v) else 0

include hpins in
theorem offset_power (hp : 0 < p)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hb : Buffered P y)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ z : ℂ, ∀ a : ℝ, (a = 0 ∨ (1/5 ≤ ‖1+z‖ ∧ a = ‖1+z‖^(-p))) →
      a ≤ 1-p*z.re + C*‖z‖^2) (v : NZ) :
    ∑ z, selected s K p z v ≤
      Vibration.rad v^(-p)*(6*Fintype.card I-p*dilation s) +
        Vibration.rad v^(-(p-2))*((8*p+16*C)*budget K q y) := by
  let r := Vibration.rad v
  have hr : 0 < r := rad_pos _
  have h (z : Flag I) : selected s K p z v ≤
      r^(-p)*(1-p*(delta s z v).re + C*‖delta s z v‖^2) := by
    have he := hc (delta s z v) (selected s K p z v / r^(-p)) (by
      unfold selected
      split
      · rename_i hv
        right
        rw [delta_len,le_div_iff₀ hr,directed,Real.div_rpow
          (show 0 ≤ length y z.1 (target s z v) from div_nonneg (norm_nonneg _) aLJ_pos.le) hr.le]
        exact ⟨by linarith only [target_ge s hs hq hpins hb hv],rfl⟩
      exact Or.inl (zero_div _))
    rwa [div_le_iff₀ (by positivity),mul_comm _ (r^(-p))] at he
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← mul_sum,← mul_sum]
  simp only [Labels.Flag,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [show Vibration.rad v^(-(p-2)) = r^(-p)*r^2 by
    rw [← Real.rpow_two r,← Real.rpow_add hr]; congr 1; ring]
  rw [mul_assoc (r^(-p)),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold r
  linarith only [mul_le_mul_of_nonneg_left (delta_sum s hpins v) hp.le,
    mul_le_mul_of_nonneg_left (delta_sq s hpins v) hC.le]

end LJ.Exp.Finite.Exact
