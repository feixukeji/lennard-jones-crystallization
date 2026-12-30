import LJExp.Atlas.LocalError
import LJExp.Atlas.Selection

/-! # Error weights and pointwise estimates for selected pairs -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)

variable {m n A B ε q ℓ κ β : ℝ} {χ : ℝ → ℝ} {I : Type}
  {P K : I → Prop} {y Y : I → Plane} (s : Stars P q y) {v : NZ} {z : Flag I}

def delta (ℓ : ℝ) (z : Flag I) (v : NZ) := ‖changeBase s ℓ z v‖ / Vibration.rad v
def angle (z : Flag I) (v : NZ) := ‖rotationError s (path v.1) z‖
def cost (K : I → Prop) (ℓ : ℝ) (z : Flag I) (v : NZ) :=
  delta s ℓ z v ^ 2 + angle s z v ^ 2 + if valid K y z.1 v then 0 else 1

lemma cost_nn (K : I → Prop) (ℓ : ℝ) (z : Flag I) (v : NZ) : 0 ≤ cost s K ℓ z v := by
  unfold cost; split <;> positivity

lemma delta_nn (ℓ : ℝ) (z : Flag I) (v : NZ) : 0 ≤ delta s ℓ z v :=
  div_nonneg (norm_nonneg _) (rad_pos _).le

variable [Fintype I] (hp : ∀ i, ¬K i → ¬P i) (hl : 0 < ℓ)

include hp hl in
lemma cost_offset (v : NZ) :
    ∑ z, (delta s ℓ z v ^ 2 + angle s z v ^ 2) ≤
      (16*ℓ^2+4)*Vibration.rad v^2*budget K q y := by
  have hr := rad_pos v
  have hd := budget_nn K q y
  have he := Intrinsic.path_length v.1
  have h₁ := shift_l2 s hp (path v.1)
  have h₂ := rotation_l2 s hp (path v.1)
  unfold l2 at h₁ h₂
  rw [← pow_mul] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he _) hd)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he _) hd)
  simp only [delta,angle,changeBase_norm s hl,div_pow,mul_pow ℓ,sum_add_distrib,← sum_div,← mul_sum]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg ℓ)) (sq_nonneg _)) h₄).trans_eq ?_
  unfold Vibration.rad at *
  field_simp; ring

include hp hl in
theorem total_cost (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hn : 2 < n) (M : ℕ) :
    ∑ z, ∑ v ∈ cut M, Vibration.wt n v * cost s K ℓ z v ≤
      (16*ℓ^2+40)*weightSum n*budget K q y := by
  have hd := budget_nn K q y
  have hw := weightSum_nonneg n
  have h (v : NZ) : ∑ z, Vibration.wt n v*(delta s ℓ z v^2+angle s z v^2) ≤
      (16*ℓ^2+4)*Vibration.rad v^(-n)*budget K q y := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (cost_offset s hp hl v) (wt_pos n v).le).trans_eq ?_
    have := rad_pos v
    unfold Vibration.wt; field_simp
  have e (z : Flag I) (v : NZ) : Vibration.wt n v*cost s K ℓ z v =
      Vibration.wt n v*(delta s ℓ z v^2+angle s z v^2) +
        if valid K y z.1 v then 0 else Vibration.wt n v := by
    rw [cost,mul_add]; split <;> simp
  simp only [e,sum_add_distrib]
  rw [sum_comm (s := univ) (t := cut M)]
  refine (add_le_add (sum_le_sum fun v _ => h v) (invalid_sum hs K hn M)).trans ?_
  rw [← sum_mul,← mul_sum]
  have hh : ∑ v ∈ cut M, Vibration.rad v^(-n) ≤ weightSum n := by
    have hu := (summable_rad hn).sum_le_tsum (cut M)
      (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
    unfold weightSum
    linarith only [hu,show 0 ≤ ∑' v : NZ, Vibration.rad v^(-n) from
      tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*ℓ^2+4)) hd
  have h₂ : 10000*(Labels.kCount K:ℝ) ≤ budget K q y := by
    unfold budget; linarith only [Labels.strain_nonneg q y]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hw]

def Regular (f : Plane → ℝ) (B : ℝ) :=
  ContDiff ℝ 2 f ∧ (∀ x, |f x| ≤ B*‖x‖^2) ∧
    (∀ x, ‖fderiv ℝ f x‖ ≤ B*‖x‖) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B

lemma Regular.mono {f : Plane → ℝ} (h : Regular f A) (hle : A ≤ B) : Regular f B :=
  ⟨h.1,fun x => (h.2.1 x).trans (by gcongr),fun x => (h.2.2.1 x).trans (by gcongr),
    fun x => (h.2.2.2 x).trans hle⟩

theorem regular_pairs {a : ℝ} (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (ha : 0 < a) :
    ∃ k B : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < B ∧ ∀ {κ β ℓ r : ℝ}, 0 < κ → κ ≤ k →
      0 < β → a ≤ ℓ → 1/2 ≤ r → ∀ z : Plane, ‖z‖ = ℓ*r →
        Regular (Wz m n χ κ β z) (B * Deformation.weight n r) := by
  obtain ⟨k,D,hk,hk',hD,h⟩ := physical_bonds hn hm hχ ha
  refine ⟨k,2*D,hk,hk',by positivity,?_⟩
  intro κ β ℓ r hκ hκ' hβ hℓ hr z hz
  have hh := h hκ hκ' hβ hℓ hr z hz
  have hp := ha.trans_le hℓ
  have hr' : 0 < r := by linarith
  have sm := Euclidean.smooth_bond m n hχ hκ (hκ'.trans hk') hβ
    (norm_pos_iff.mp (show 0 < ‖z‖ by rw [hz]; positivity))
  have hw : 0 ≤ D*Deformation.weight n r := by unfold Deformation.weight; positivity
  have h₂ := mixed sm hw (fun x y => (hh x y).2)
  have h₀ := deriv_zero (sm.differentiable (by norm_num) _) (fun y => (hh 0 y).1)
  rw [mul_assoc]
  refine ⟨sm,fun x => (hh 0 x).1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hw]) (sq_nonneg _)),fun x => ?_,h₂⟩
  simpa only [h₀,sub_zero] using force_lip sm (by positivity) h₂ 0 x

def uniform (F : Plane → Plane → ℝ) (n ℓ B : ℝ) := ∀ r : ℝ, 1/2 ≤ r →
  ∀ z : Plane, ‖z‖ = ℓ*r → Regular (F z) (B * Deformation.weight n r)

variable {F : Plane → Plane → ℝ}

include hl in
lemma uniform.ideal (h : uniform F n ℓ B) (v : NZ) :
    Regular (F (triPoint ℓ v.1)) (B * Vibration.wt n v) :=
  h _ (le_trans (by norm_num) (rad_one v)) _ (norm_scaled hl v)

include hl in
lemma uniform.forces (h : uniform F n ℓ B) : Forces F n ℓ B := by
  intro v f
  obtain ⟨sm,hv,_,h₂⟩ := h.ideal hl v
  exact ⟨sm,deriv_zero (sm.differentiable (by norm_num) _) hv,h₂⟩

omit [Fintype I] in
include hl in
lemma uniform.changed (hn : 2 < n) (h : uniform F n ℓ B) (hB : 0 ≤ B)
    (s : Stars P q (Gen.resc ℓ Y)) (z : Flag I) (v : NZ)
    (hr : 1/2 ≤ length (Gen.resc ℓ Y) z.1 (target s z v))
    (hg : Vibration.rad v ≤ 5*length (Gen.resc ℓ Y) z.1 (target s z v)) :
    Regular (F (triPoint ℓ v.1 + changeBase s ℓ z v))
      (B * (200^n * 200^2) * Vibration.wt n v) := by
  rw [changeBase_eq hl]
  have e := h _ hr _ (show ‖(flagFrame s z).symm (Y (target s z v)-Y z.1)‖ =
    ℓ * length (Gen.resc ℓ Y) z.1 (target s z v) by rw [LinearIsometryEquiv.norm_map,bond_length hl])
  exact e.mono ((mul_le_mul_of_nonneg_left
    (Deformation.weight_le hn (rad_pos v) (d := length (Gen.resc ℓ Y) z.1 (target s z v))
      (by linarith only [hg,hr])) hB).trans_eq (by
      rw [← mul_assoc]; rfl))

end LJ.Exp.Atlas
