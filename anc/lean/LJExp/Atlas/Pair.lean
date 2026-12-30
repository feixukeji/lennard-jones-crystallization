import LJExp.Atlas.Bond

/-! # Paired and unpaired terms of the entropy comparison -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)
open Deformation.Intrinsic (read)

variable {I : Type} {P K : I → Prop} {q n ℓ A B ε D : ℝ} {F : Plane → Plane → ℝ}
  {L : Response} {y Y : I → Plane} (s : Stars P q y)

def jet (f : Plane → ℝ) (a x : Plane) := f a + fderiv ℝ f a x

def residual (K : I → Prop) (z : Flag I) (v : NZ) (w : I → Plane) :=
  if valid K y z.1 v then twist s z v (read w (move s v.1 z)) else -Intrinsic.step s w z v.1

def linear (F : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response)
    (z : Flag I) (v : NZ) (u : I → Plane) :=
  work s F ℓ L z v (read u z) (read u (move s v.1 z))

def rest (K : I → Prop) (F : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response)
    (z : Flag I) (v : NZ) (u w : I → Plane) :=
  let f := F (triPoint ℓ v.1)
  let x := Intrinsic.step s u z v.1
  jet f x (Intrinsic.step s w z v.1) + linear s F ℓ L z v u +
    fderiv ℝ f x (residual s K z v w)

def pay (K : I → Prop) (n ℓ : ℝ) (z : Flag I) (v : NZ) (u : I → Plane) :=
  Vibration.wt n v*cost s K ℓ z v*(‖u z.1‖^2+‖u (target s z v)‖^2)

def moved (z : Flag I) (v : NZ) (u : I → Plane) :=
  Intrinsic.step s u z v.1 + twist s z v (read u (move s v.1 z))

lemma read_norm (z : Flag I) (u : I → Plane) : ‖read u z‖ = ‖u z.1‖ := Local.norm_rp _ _

lemma moved_norm (z : Flag I) (v : NZ) (u : I → Plane) :
    ‖moved s z v u‖ = ‖siteFrame s (target s z v) (u (target s z v)) -
      siteFrame s z.1 (u z.1)‖ := by rw [moved,twist_eq,LinearIsometryEquiv.norm_map]; rfl

lemma step_sq (z : Flag I) (v : NZ) (u : I → Plane) :
    ‖Intrinsic.step s u z v.1‖^2 ≤ 2*(‖u z.1‖^2+‖u (target s z v)‖^2) := by
  rw [Intrinsic.step,norm_sub_rev]
  exact (norm_sq_sub_le _ _).trans_eq (by rw [read_norm,read_norm]; rfl)

lemma residual_sq (K : I → Prop) (ℓ : ℝ) (z : Flag I) (v : NZ) (u : I → Plane) :
    ‖residual s K z v u‖^2 ≤ 2*cost s K ℓ z v * (‖u z.1‖^2+‖u (target s z v)‖^2) := by
  rw [residual,cost]
  split
  · rw [twist_norm,read_norm,mul_pow]
    have e : angle s z v ^ 2 ≤ 2*(delta s ℓ z v ^ 2 + angle s z v ^ 2+0) := by
      linarith only [sq_nonneg (delta s ℓ z v),sq_nonneg (angle s z v)]
    exact mul_le_mul e (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) (by positivity)
  rw [norm_neg]
  exact (step_sq s z v u).trans (mul_le_mul_of_nonneg_right (by
    linarith only [sq_nonneg (delta s ℓ z v),sq_nonneg (angle s z v)]) (by positivity))

lemma terms (K : I → Prop) (ℓ : ℝ) (z : Flag I) (v : NZ) (u : I → Plane) :
    delta s ℓ z v ^ 2 * ‖Intrinsic.step s u z v.1‖^2 + ‖twist s z v (read u (move s v.1 z))‖^2 ≤
      2 * cost s K ℓ z v * (‖u z.1‖^2+‖u (target s z v)‖^2) := by
  rw [twist_norm,read_norm,mul_pow]
  let a := ‖u z.1‖^2+‖u (target s z v)‖^2
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : ‖u (move s v.1 z).1‖^2 ≤ 2*a :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (by change a ≤ 2*a; linarith)
  have h₁ := mul_le_mul_of_nonneg_left (step_sq s z v u) (sq_nonneg (delta s ℓ z v))
  have h₂ := mul_le_mul_of_nonneg_left ht (sq_nonneg (‖rotationError s (path v.1) z‖))
  have h₃ : 0 ≤ (if valid K y z.1 v then 0 else 1:ℝ)*a := by split <;> positivity
  unfold cost angle
  unfold a at *
  linarith only [h₁,h₂,h₃]

lemma strength (hd : 0 < D) (he : 0 < ε) : 100*D ≤ unitCost D ε :=
  le_add_of_nonneg_right (by positivity)

variable (hl : 0 < ℓ) (hd : 0 < D) (he : 0 < ε)
  (hex : Expansion F n ℓ A L) (ha : A ≤ D)

include hl hd he hex ha in
lemma paired (z : Flag I) (v : NZ) (hv : valid K y z.1 v)
    (hf : Regular (F (triPoint ℓ v.1)) (D*Vibration.wt n v))
    (hg : Regular (F (triPoint ℓ v.1+changeBase s ℓ z v)) (D*Vibration.wt n v))
    (u w : I → Plane) :
    rest s K F ℓ L z v u w -
        jet (F (triPoint ℓ v.1+changeBase s ℓ z v)) (moved s z v u) (moved s z v w) ≤
      2*unitCost D ε*(1+1/ℓ)^2*pay s K n ℓ z v u + ε*Vibration.wt n v*‖moved s z v w‖^2 := by
  let f := F (triPoint ℓ v.1)
  let g := F (triPoint ℓ v.1+changeBase s ℓ z v)
  let x := Intrinsic.step s u z v.1
  let e := twist s z v (read u (move s v.1 z))
  let a := changeBase s ℓ z v
  let b := moved s z v w
  let r := delta s ℓ z v
  let k := Vibration.wt n v
  have hk : 0 < k := wt_pos _ _
  have hr : 0 ≤ r := delta_nn _ _ _ _
  let R := (1+1/ℓ)*r
  have hr' : r ≤ R := le_mul_of_one_le_left hr (le_add_of_nonneg_right (by positivity))
  have hr₀ := hr.trans hr'
  have hab : A*k*r ≤ D*k*R := mul_le_mul (mul_le_mul_of_nonneg_right ha hk.le) hr' hr
    (by positivity)
  have h : f x - g (x+e) + (fderiv ℝ f x b - fderiv ℝ g (x+e) b) +
      L v x a + fderiv ℝ f x e ≤ unitCost D ε*k*(R^2*‖x‖^2+‖e‖^2)+ε*k*‖b‖^2 := by
    rcases le_total r (ℓ/2) with hh|hh
    · have h₀ : ‖a‖ ≤ ℓ*Vibration.rad v/2 :=
        ((div_le_iff₀ (rad_pos v)).mp hh).trans_eq (by ring)
      obtain ⟨h₁,h₂⟩ := hex v a h₀
      refine close_error hd he hk.le hr₀ hf.1 hg.1 hg.2.2.2
        (h₁.mono hab)
        ((h₂ x).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
        hk.le) (pow_le_pow_left₀ hr hr' 2) (sq_nonneg r) (by positivity)) (sq_nonneg _)
    have hh' : 1/2 ≤ R := by
      unfold R
      have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/ℓ)
      rw [show 1/ℓ*(ℓ/2) = 1/2 by field_simp] at h₁
      linarith
    exact far_error hd he hk.le hh' (hf.2.1 _) (hg.2.1 _) (hf.2.2.1 _) (hg.2.2.1 _)
      ((hex.bound hl v a x).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)))
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add ?_ le_rfl))
  · simp only [rest,linear,work,jet,residual,ite_eq_left hv,moved,b,f,g,e,a,x,Intrinsic.step,map_add]
    ring
  have hu := unitCost_pos hd he
  have hn : 1 ≤ (1+1/ℓ)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hh : R^2*‖x‖^2+‖e‖^2 ≤ (1+1/ℓ)^2*(r^2*‖x‖^2+‖e‖^2) := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖e‖)]
  exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (terms s K ℓ z v u) (sq_nonneg _))) (mul_pos hu hk).le).trans_eq (by unfold pay k; ring)

include hl hd he hex ha in
lemma unpaired (z : Flag I) (v : NZ) (hv : ¬valid K y z.1 v)
    (hf : Regular (F (triPoint ℓ v.1)) (D*Vibration.wt n v)) (u w : I → Plane) :
    rest s K F ℓ L z v u w ≤ 2*unitCost D ε*(1+1/ℓ)^2*pay s K n ℓ z v u := by
  let f := F (triPoint ℓ v.1)
  let r := delta s ℓ z v
  let a := changeBase s ℓ z v
  let x := Intrinsic.step s u z v.1
  let e := twist s z v (read u (move s v.1 z))
  let b := ‖u z.1‖^2+‖u (target s z v)‖^2
  let k := Vibration.wt n v
  have hr : 0 ≤ r := delta_nn _ _ _ _
  have hk : 0 < k := wt_pos _ _
  have eq : rest s K F ℓ L z v u w = f x + L v x a + fderiv ℝ f x e := by
    simp only [rest,linear,work,jet,residual,ite_eq_right hv,map_neg,f,x,a,e,Intrinsic.step]; ring
  have hr' : |L v x a| ≤ D*k*r*‖x‖^2 := (hex.bound hl v a x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hk.le) hr) (sq_nonneg _))
  have h₀ : |fderiv ℝ f x e| ≤ D*k*‖x‖*‖e‖ :=
    (fderiv ℝ f x).le_of_opNorm_le (hf.2.2.1 x) _
  have hh : f x + L v x a + fderiv ℝ f x e ≤
      3*D*k*‖x‖^2 + D*k*(r^2*‖x‖^2+‖e‖^2) := by
    have hl' : |f x| ≤ D*k*‖x‖^2 := hf.2.1 x
    have hp := mul_pos hd hk
    linarith only [(abs_le.mp hl').2,(abs_le.mp hr').2,(abs_le.mp h₀).2,
      mul_nonneg hp.le (sq_nonneg (r*‖x‖-‖x‖/2)),mul_nonneg hp.le (sq_nonneg (‖x‖/2-‖e‖)),
      mul_nonneg hp.le (sq_nonneg ‖x‖)]
  have hpay : b ≤ cost s K ℓ z v * b := le_mul_of_one_le_left
    (by unfold b; positivity) (by rw [cost,ite_eq_right hv]; exact le_add_of_nonneg_left (by positivity))
  have h₁ : ‖x‖^2 ≤ 2*cost s K ℓ z v*b :=
    (step_sq s z v u).trans ((mul_le_mul_of_nonneg_left hpay (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_assoc ..).symm)
  have h₂ : r^2*‖x‖^2+‖e‖^2 ≤ 2*cost s K ℓ z v*b := terms s K ℓ z v u
  rw [eq]
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*D*k))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D*k))).trans ?_)
  have hn := unitCost_pos hd he
  have hc : 4*D ≤ unitCost D ε*(1+1/ℓ)^2 := by
    refine le_trans (b := unitCost D ε) (by linarith only [hd,strength hd he]) ?_
    exact le_mul_of_one_le_right hn.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hcost := cost_nn s K ℓ z v
  have hb : 0 ≤ b := by unfold b; positivity
  change _ ≤ 2*unitCost D ε*(1+1/ℓ)^2*(k*cost s K ℓ z v*b)
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ k*cost s K ℓ z v*b by positivity)]

end LJ.Exp.Atlas
