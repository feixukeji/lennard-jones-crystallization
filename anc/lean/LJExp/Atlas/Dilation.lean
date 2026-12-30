import LJExp.Atlas.Spokes

/-! # Cancellation of frame rotations

For a fixed step, translating the flag by the step is a permutation.
Flipping the directed edge conjugates the relative rotation. Its sum
therefore differs from the identity only at second order. The sum of
the step errors is a scalar dilation, common to all six directions.
-/

open Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q : ℝ} {y : I → Plane} (s : Stars P q y)

lemma turn_flip (z : Flag I) (k : Fin 6) : turnError s z (roll s k z) =
    -(conj (frame s (Labels.turn k z))*frame s (s.f (Labels.turn k z))) - 1 := by
  rw [turnError,roll,Equiv.trans_apply,Equiv.trans_apply,frame_turn,frame_turn,map_mul]
  have e : root (3-k) = -conj (root k) := by
    have h := root_add (3-k) k
    rw [sub_add_cancel,root_three] at h
    linear_combination -conj (root k) * h - root (3-k) * conj_unit (root_norm k)
  rw [e]; ring

lemma turn_pair (z : Flag I) (k : Fin 6) :
    turnError s (Labels.turn (-k) (s.f (Labels.turn k z)))
      (roll s k (Labels.turn (-k) (s.f (Labels.turn k z)))) =
      conj (turnError s z (roll s k z)) := by
  rw [turn_flip,turn_flip,Labels.turn_turn,neg_add_cancel,Labels.turn_zero,
    show s.f (s.f _) = _ from s.flip_inv _,map_sub,map_neg,map_mul,starRingEnd_self_apply,
    map_one,mul_comm]

lemma unit_remainder {t : ℂ} (h : ‖t‖ = 1) :
    (t-1) + conj (t-1) = -(↑(‖t-1‖^2 : ℝ) : ℂ) := by
  have e := Complex.mul_conj (t-1)
  rw [Complex.normSq_eq_norm_sq,map_sub,map_one] at e
  rw [map_sub,map_one]
  linear_combination -e + conj_unit h

variable [Fintype I]

lemma turn_sum (hp : ∀ i, ¬K i → ¬P i) (k : Fin 6) :
    ‖∑ z, turnError s z (roll s k z)‖ ≤ budget K q y := by
  let T := fun z => turnError s z (roll s k z)
  have h : ∑ z, conj (T z) = ∑ z, T z := by
    let e := ((Labels.turn k).trans s.f).trans (Labels.turn (-k))
    exact (sum_congr rfl (fun z _ => (turn_pair s z k).symm)).trans (Equiv.sum_comp e T)
  have ht (z) : ‖T z + conj (T z)‖ = ‖T z‖^2 := by
    unfold T turnError
    rw [unit_remainder (by rw [norm_mul,RCLike.norm_conj,frame_unit,frame_unit,one_mul]),
      norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have e := norm_sum_le (univ : Finset (Flag I)) (fun z => T z + conj (T z))
  simp only [ht,sum_add_distrib,h,← two_mul,norm_mul] at e
  norm_num at e
  change ‖∑ z, T z‖ ≤ _
  have ht' : ∑ z, ‖T z‖^2 ≤ budget K q y := turn_sq s hp k
  linarith only [e,ht',budget_nn K q y]

def dilation := ∑ i, (‖axis s i‖-6)

omit [Fintype I] in
lemma vector_sum (i : I) (k : Fin 6) :
    ∑ j : Fin 6, edgeError s k (i,j) = root k * ↑(‖axis s i‖-6 : ℝ) := by
  let f := fun j => conj (frame s (i,j)) * spoke s i j
  have h : ∑ j, f j = (‖axis s i‖ : ℂ) := by
    simp only [f,frame,map_mul,mul_assoc,← mul_sum]
    change conj (direction (axis s i)) * axis s i = _
    have he := congrArg (conj (direction (axis s i)) * ·) (scale_dir (axis s i))
    rw [mul_left_comm,conj_unit (dir_norm _),mul_one] at he
    exact he.symm
  have hh (j : Fin 6) : edgeError s k (i,j) = root k * f (j+k) - root k := by
    rw [edgeError,edge]; rfl
  simp only [hh,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show ∑ j, f (j+k) = ∑ j, f j from Equiv.sum_comp (Equiv.addRight k) f,h,Complex.ofReal_sub]
  push_cast; ring

lemma edge_sum (k : Fin 6) : ∑ z, edgeError s k z = root k * (dilation s : ℂ) := by
  rw [Fintype.sum_prod_type,dilation,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i _ => vector_sum s i k

lemma dilation_upper (K : I → Prop) :
    dilation s ≤ Faces.radial aLJ y (Faces.free K) (Labels.nb s.f) + 6 * Labels.kCount K := by
  let f := fun i => ‖axis s i‖ - 6
  have h (i) : f i ≤ ∑ k, (‖y (Labels.nb s.f i k)-y i‖ / aLJ - 1) := by
    have h₁ := norm_sum_le univ (fun k => conj (root k)*spoke s i k)
    simp only [norm_mul,RCLike.norm_conj,root_norm,one_mul] at h₁
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    norm_num
    simp only [spoke,Six.Z_norm aLJ_pos] at h₁
    exact sub_le_sub h₁ le_rfl
  have h' (i) : f i ≤ 6 := by
    refine (h i).trans ?_
    have he (k) : ‖y (Labels.nb s.f i k)-y i‖ / aLJ - 1 ≤ 1 := by
      have hn := spoke_le s i k
      rw [spoke,Six.Z_norm aLJ_pos] at hn
      linarith
    exact (sum_le_sum (s := univ) fun k _ => he k).trans_eq (by simp)
  change ∑ i, f i ≤ _
  rw [← sum_add_sum_compl (Faces.free K)]
  refine add_le_add (sum_le_sum fun i _ => h i) ?_
  exact (sum_le_sum fun i _ => h' i).trans_eq (by
    rw [sum_const,Faces.fixed_card,nsmul_eq_mul,mul_comm])

end LJ.Exp.Atlas
