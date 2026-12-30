import LJExp.Atlas.Dilation

/-! # Averaging a transported word

The errors produced by appending a step are products of a previous
frame change and the one-step errors. The factors can be summed by
Cauchy--Schwarz because each intermediate flag is visited once.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap
open Labels (Flag Stars)

variable {I : Type} [Fintype I] {a b D : ℝ}

def l2 (f : I → ℂ) (a D : ℝ) := ∑ i, ‖f i‖^2 ≤ a^2 * D

lemma l2.cross {f g : I → ℂ} (hf : l2 f a D) (hg : l2 g b D) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ D) : ∑ i, ‖f i‖ * ‖g i‖ ≤ a*b*D := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖g i‖)).trans
    ((mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

lemma l2.product {f g : I → ℂ} (hf : l2 f a D) (hg : l2 g b D) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ D) : ‖∑ i, f i * g i‖ ≤ a*b*D := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact hf.cross hg ha hb hd

lemma l2.plus {f g u : I → ℂ} (hf : l2 f a D) (hg : l2 g b D) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ D) (h : ∀ i, ‖u i‖ ≤ ‖f i‖ + ‖g i‖) :
    l2 u (a+b) D := by
  have he (i) : ‖u i‖^2 ≤ ‖f i‖^2+‖g i‖^2+2*(‖f i‖*‖g i‖) :=
    (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (by ring)
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have h' := hf.cross hg ha hb hd
  unfold l2 at hf hg
  linarith only [hf,hg,h']

lemma l2.perm {f : I → ℂ} (h : l2 f a D) (e : Equiv.Perm I) : l2 (fun i => f (e i)) a D := by
  rw [l2,Equiv.sum_comp e (fun i => ‖f i‖^2)]; exact h

lemma l2.mono {f : I → ℂ} (h : l2 f a D) (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ D) :
    l2 f b D := le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) hd)

variable {P K : I → Prop} {q : ℝ} {y : I → Plane} (s : Stars P q y)
  (hp : ∀ i, ¬K i → ¬P i)

def rotationError (l : List (Fin 6)) (z : Flag I) := turnError s z (walk s l z)

include hp in
lemma edge_l2 (k : Fin 6) : l2 (edgeError s k) 1 (budget K q y) := by
  rw [l2,one_pow,one_mul]
  linarith only [edges_sq s hp k,budget_nn K q y]

include hp in
lemma roll_l2 (k : Fin 6) : l2 (fun z => turnError s z (roll s k z)) 1 (budget K q y) := by
  rw [l2,one_pow,one_mul]
  exact turn_sq s hp k

include hp in
lemma rotation_l2 (l : List (Fin 6)) : l2 (rotationError s l) l.length (budget K q y) := by
  induction l with
  | nil => simp [l2,rotationError,walk,turnError,frame_conj]
  | cons k l ih =>
    rw [List.length_cons,Nat.cast_succ]
    refine ih.plus ((roll_l2 s hp k).perm (walk s l)) (Nat.cast_nonneg _) zero_le_one
      (budget_nn _ _ _) fun z => ?_
    simp only [rotationError,walk,Equiv.trans_apply,turn_norm]
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

include hp in
lemma rotation_sum (l : List (Fin 6)) :
    ‖∑ z, rotationError s l z‖ ≤ (l.length:ℝ)^2 * budget K q y := by
  induction l with
  | nil => simp [rotationError,walk,turnError,frame_conj]
  | cons k l ih =>
    let g := fun z => turnError s (walk s l z) (roll s k (walk s l z))
    have e (z) : rotationError s (k::l) z =
        rotationError s l z + g z + rotationError s l z * g z := turn_comp s _ (walk s l z) _
    have hg : ‖∑ z, g z‖ ≤ budget K q y := by
      rw [show ∑ z, g z = ∑ z, turnError s z (roll s k z) from
        Equiv.sum_comp (walk s l) (fun z => turnError s z (roll s k z))]
      exact turn_sum s hp k
    have h := (rotation_l2 s hp l).product ((roll_l2 s hp k).perm (walk s l))
      (Nat.cast_nonneg _) zero_le_one (budget_nn _ _ _)
    simp only [e,sum_add_distrib,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ih hg)) h).trans ?_)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (budget_nn K q y)]

def extra (k : Fin 6) (l : List (Fin 6)) (z : Flag I) :=
  (1+rotationError s l z)*edgeError s k (walk s l z) + rotationError s l z*root k

omit [Fintype I] in
lemma shift_append (k : Fin 6) (l : List (Fin 6)) (z : Flag I) :
    shiftError s z (k::l) = shiftError s z l + extra s k l z := by
  rw [shiftError,shiftError,show endpoint (k::l) = Local.eu k + endpoint l from rfl,
    coord_add,coord_unit,vector_comp s z (walk s l z)]
  simp only [extra,edgeError,rotationError,walk,Equiv.trans_apply]; ring

include hp in
lemma extra_l2 (k : Fin 6) (l : List (Fin 6)) :
    l2 (extra s k l) (1+l.length) (budget K q y) := by
  refine ((edge_l2 s hp k).perm (walk s l)).plus (rotation_l2 s hp l) zero_le_one
    (Nat.cast_nonneg _) (budget_nn _ _ _) fun z => ?_
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,root_norm,mul_one]
  simp only [rotationError,turnError,add_sub_cancel,norm_mul,RCLike.norm_conj,frame_unit,one_mul]

include hp in
lemma shift_l2 (l : List (Fin 6)) :
    l2 (fun z => shiftError s z l) ((l.length:ℝ)^2) (budget K q y) := by
  induction l with
  | nil =>
    have h (z) : shiftError s z [] = 0 := by
      simp [shiftError,walk,endpoint,coord,Gen.tri_zero,vector,Six.Z,
        show toC 0 = 0 from rfl]
    simp [l2,h]
  | cons k l ih =>
    rw [List.length_cons,Nat.cast_succ]
    refine (ih.plus (extra_l2 s hp k l) (by positivity) (by positivity) (budget_nn _ _ _)
      (fun z => by rw [shift_append]; exact norm_add_le _ _)).mono
      (by positivity) ?_ (budget_nn _ _ _)
    linarith only [Nat.cast_nonneg (α := ℝ) l.length]

include hp in
lemma extra_sum (k : Fin 6) (l : List (Fin 6)) :
    ‖(∑ z, extra s k l z) - root k * (dilation s : ℂ)‖ ≤
      ((l.length:ℝ)+(l.length:ℝ)^2)*budget K q y := by
  have e (z) : extra s k l z = edgeError s k (walk s l z) +
      rotationError s l z * edgeError s k (walk s l z) + rotationError s l z * root k := by
    unfold extra; ring
  simp only [e,sum_add_distrib]
  rw [Equiv.sum_comp (walk s l) (edgeError s k),edge_sum,add_assoc,add_sub_cancel_left,← sum_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,root_norm,mul_one,add_mul]
  refine add_le_add ?_ (rotation_sum s hp l)
  exact ((rotation_l2 s hp l).product ((edge_l2 s hp k).perm (walk s l)) (Nat.cast_nonneg _)
    zero_le_one (budget_nn _ _ _)).trans_eq (by rw [mul_one])

include hp in
lemma shift_sum (l : List (Fin 6)) :
    ‖(∑ z, shiftError s z l) - coord (endpoint l) * (dilation s : ℂ)‖ ≤
      (l.length:ℝ)^3 * budget K q y := by
  induction l with
  | nil =>
    simp [shiftError,walk,endpoint,coord,Gen.tri_zero,vector,Six.Z,show toC 0 = 0 from rfl]
  | cons k l ih =>
    simp only [shift_append,sum_add_distrib,List.length_cons,Nat.cast_succ]
    rw [show endpoint (k::l) = Local.eu k + endpoint l from rfl,coord_add,coord_unit,
      add_comm (root k),add_mul,add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add ih (extra_sum s hp k l)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) l.length])
      (budget_nn _ _ _)

end LJ.Exp.Atlas
