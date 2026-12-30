import LJExp.Atlas.Force

/-! # Physical displacements in the starting frame of a transported bond -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)

def encode : Plane ≃ₗᵢ[ℝ] ℂ where
  toFun := toC
  invFun w := !₂[w.re,w.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by apply Complex.ext <;> simp [toC]
  norm_map' := Six.norm_toC

lemma encode_apply (x : Plane) : encode x = toC x := rfl

def act (a : ℂ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => encode.symm (a * encode x)
      map_add' := fun x y => by rw [map_add,mul_add,map_add]
      map_smul' := fun r x => by rw [map_smul,mul_smul_comm,map_smul]; rfl }

lemma encode_act (a : ℂ) (x : Plane) : encode (act a x) = a * encode x :=
  encode.apply_symm_apply _

lemma act_norm (a : ℂ) (x : Plane) : ‖act a x‖ = ‖a‖ * ‖x‖ := by
  rw [← encode.norm_map,encode_act,norm_mul,encode.norm_map]

lemma act_sum {S : Type} [Fintype S] (a : S → ℂ) (x : Plane) :
    ∑ i, act (a i) x = act (∑ i, a i) x := by
  apply encode.injective
  simp only [map_sum,encode_act,sum_mul]

def spin {a : ℂ} (ha : ‖a‖ = 1) : Rotation :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := act a
      map_add' := map_add _
      map_smul' := map_smul _
      norm_map' := fun x => (act_norm a x).trans (by rw [ha,one_mul]) } rfl

lemma spin_apply {a : ℂ} (ha : ‖a‖ = 1) (x : Plane) :
    encode (spin ha x) = a * encode x := encode_act _ _

lemma spin_symm {a : ℂ} (ha : ‖a‖ = 1) (x : Plane) :
    encode ((spin ha).symm x) = conj a * encode x := by
  conv_rhs => rw [← (spin ha).apply_symm_apply x]
  rw [spin_apply,← mul_assoc,conj_unit ha,one_mul]

variable {I : Type} {P K : I → Prop} {q ℓ : ℝ} {y Y : I → Plane} (s : Stars P q y)

def siteFrame (i : I) : Rotation := spin (dir_norm (axis s i))
def flagFrame (z : Flag I) : Rotation := spin (frame_unit s z)

lemma flag_read (u : I → Plane) (z : Flag I) :
    flagFrame s z (Intrinsic.read u z) = siteFrame s z.1 (u z.1) := by
  apply encode.injective
  rw [flagFrame,siteFrame,spin_apply,spin_apply,frame,Intrinsic.read]
  rw [encode_apply,encode_apply,root_rp,← show root (-z.2) = Six.omega^(-z.2).val from rfl,
    ← mul_assoc,mul_assoc _ (root z.2),
    ← root_add,add_neg_cancel,root_zero,mul_one]

def changeBase (ℓ : ℝ) (z : Flag I) (v : NZ) :=
  ℓ • encode.symm (shiftError s z (path v.1))

def twist (z : Flag I) (v : NZ) := act (rotationError s (path v.1) z)

lemma changeBase_norm (hl : 0 < ℓ) (z : Flag I) (v : NZ) :
    ‖changeBase s ℓ z v‖ = ℓ * ‖shiftError s z (path v.1)‖ := by
  rw [changeBase,norm_smul,Real.norm_of_nonneg hl.le,encode.symm.norm_map]

lemma twist_norm (z : Flag I) (v : NZ) (x : Plane) :
    ‖twist s z v x‖ = ‖rotationError s (path v.1) z‖ * ‖x‖ := act_norm _ _

lemma changeBase_eq (hl : 0 < ℓ) (s : Stars P q (Gen.resc ℓ Y)) (z : Flag I) (v : NZ) :
    triPoint ℓ v.1 + changeBase s ℓ z v =
      (flagFrame s z).symm (Y (move s v.1 z).1-Y z.1) := by
  apply encode.injective
  rw [changeBase,map_add,map_smul,encode.apply_symm_apply,shiftError,path_end,
    Local.triPoint_smul,map_smul,flagFrame,spin_symm]
  have e (i j : I) : ℓ • Six.Z aLJ (Gen.resc ℓ Y j-Gen.resc ℓ Y i) = encode (Y j-Y i) := by
    have := aLJ_pos
    rw [Gen.resc,Gen.resc,← smul_sub,Six.Z]
    rw [← encode_apply,map_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_div]
    have h₁ : (ℓ:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have h₂ : (aLJ:ℂ) ≠ 0 := by exact_mod_cast aLJ_pos.ne'
    field_simp
  rw [smul_sub,vector,← mul_smul_comm,e,coord,← encode_apply,add_sub_cancel]; rfl

lemma twist_eq (z : Flag I) (v : NZ) (u : I → Plane) :
    Intrinsic.step s u z v.1 + twist s z v (Intrinsic.read u (move s v.1 z)) =
      (flagFrame s z).symm (siteFrame s (move s v.1 z).1 (u (move s v.1 z).1) -
        siteFrame s z.1 (u z.1)) := by
  rw [← flag_read s u (move s v.1 z),← flag_read s u z]
  apply encode.injective
  rw [Intrinsic.step,map_add,map_sub,twist,encode_act,flagFrame,spin_symm,map_sub,
    flagFrame,spin_apply,spin_apply,rotationError,turnError]
  unfold move
  linear_combination encode (Intrinsic.read u z) * frame_conj s z

theorem physical_eq (hl : 0 < ℓ) (s : Stars P q (Gen.resc ℓ Y))
    (z : Flag I) (v : NZ) (u : I → Plane) (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) :
    let w := move s v.1 z
    Wz m n χ κ β (Y w.1-Y z.1) (siteFrame s w.1 (u w.1)-siteFrame s z.1 (u z.1)) =
      Wz m n χ κ β (triPoint ℓ v.1 + changeBase s ℓ z v)
        (Intrinsic.step s u z v.1 + twist s z v (Intrinsic.read u w)) := by
  intro w
  rw [changeBase_eq hl,twist_eq,Pinned.frame]

variable [Fintype I] (hp : ∀ i, ¬K i → ¬P i)

include hp in
lemma change_sum (hl : 0 < ℓ) (v : NZ) :
    ‖(∑ z, changeBase s ℓ z v)-dilation s • triPoint ℓ v.1‖ / Vibration.rad v ≤
      8*ℓ*Vibration.rad v^2*budget K q y := by
  have hr := rad_pos v
  have hd := budget_nn K q y
  rw [div_le_iff₀ hr,← encode.norm_map,map_sub,map_sum,map_smul,Local.triPoint_smul,map_smul]
  simp only [changeBase,map_smul,LinearIsometryEquiv.apply_symm_apply,← mul_sum,
    Complex.real_smul]
  rw [show ∀ a b : ℂ, (ℓ:ℂ)*a - (dilation s:ℂ)*((ℓ:ℂ)*b) =
      (ℓ:ℂ)*(a-b*(dilation s:ℂ)) by intros; ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hl.le]
  have h := shift_sum s hp (path v.1)
  rw [path_end] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Intrinsic.path_length v.1) 3) hd)) hl.le).trans_eq ?_
  unfold Vibration.rad; ring

include hp in
lemma twist_sum (v : NZ) (x : Plane) : ‖∑ z, twist s z v x‖ ≤
    4*Vibration.rad v^2*budget K q y*‖x‖ := by
  unfold twist
  rw [act_sum (fun z => rotationError s (path v.1) z),act_norm]
  refine mul_le_mul_of_nonneg_right ((rotation_sum s hp _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (budget_nn _ _ _)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Intrinsic.path_length v.1) 2).trans_eq
    (by unfold Vibration.rad; ring)

end LJ.Exp.Atlas
