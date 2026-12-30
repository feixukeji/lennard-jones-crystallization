import LJExp.Atlas.Model
import LJExp.Six.Frame

/-! # Rotations and normalized physical edges

Choose the frame by aligning the sum of the six spokes after undoing
their ideal rotations. Thus the sum of the errors in that frame has
zero transverse component, including at a partially paired star.
-/

open Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap
open Labels (Flag Stars)
open Six (omega omega_turn Z Z_sub Z_norm norm_toC)

def root (k : Fin 6) := omega ^ k.val
def coord (v : Low.Site) := toC (triPoint 1 v)

lemma root_norm (k) : ‖root k‖ = 1 := (omega_turn.pow _).unit

lemma root_add (j k : Fin 6) : root (j+k) = root j * root k := by
  rw [root,root,root,← pow_add]
  rcases (show j.val+k.val = (j+k).val ∨ j.val+k.val = (j+k).val+6 from
    (by revert j k; decide)) with h|h
  · rw [h]
  rw [h,pow_add,omega_turn.six,mul_one]

@[simp] lemma root_zero : root 0 = 1 := pow_zero _

lemma root_rp (k : ℕ) (x : Plane) : toC (Local.rp k x) = omega^k * toC x := by
  induction k with
  | zero => simp [Local.rp]
  | succ k ih => rw [Local.rp,Six.toC_rot,ih,pow_succ',mul_assoc]

lemma root_three : root 3 = -1 := by
  have h := root_rp 3 (triPoint 1 (1,0))
  have h₁ : toC (triPoint 1 (1,0)) = 1 := by apply Complex.ext <;> simp [toC,triPoint]
  rw [show Local.rp 3 (triPoint 1 (1,0)) = -(triPoint 1 (1,0)) from
    Local.rot6_pow3 _,show toC (-(triPoint 1 (1,0))) = -toC (triPoint 1 (1,0)) from rfl,
    h₁,mul_one] at h
  exact h.symm

lemma coord_unit (k : Fin 6) : coord (Local.eu k) = root k := by
  have h := Local.lat_eu (triPoint 1 (1,0)) k
  have he (v : Low.Site) : Local.lat (triPoint 1 (1,0)) v = triPoint 1 v := by
    ext i
    fin_cases i <;> simp [Local.lat,triPoint,Local.rot6_apply0,Local.rot6_apply1] <;> ring
  rw [he] at h
  rw [coord,h,root_rp,show toC (triPoint 1 (1,0)) = 1 by apply Complex.ext <;> simp [toC,triPoint],
    mul_one]; rfl

lemma coord_add (v w : Low.Site) : coord (v+w) = coord v + coord w := by
  have h := triPoint_sub 1 (v+w) w
  rw [add_sub_cancel_right] at h
  rw [coord,sub_eq_iff_eq_add.mp h]
  rfl

lemma conj_unit {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

lemma unit_sub {z : ℂ} (hz : ‖z‖ = 1) (x : ℂ) : ‖conj z * x-1‖ = ‖x-z‖ := by
  rw [← conj_unit hz,← mul_sub,norm_mul,RCLike.norm_conj,hz,one_mul]

def direction (w : ℂ) : ℂ := if w = 0 then 1 else w / ↑‖w‖

lemma dir_norm (w : ℂ) : ‖direction w‖ = 1 := by
  unfold direction
  split
  · exact norm_one
  · rename_i h
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

lemma scale_dir (w : ℂ) : (‖w‖ : ℂ) * direction w = w := by
  unfold direction
  split
  · simp_all
  · rename_i h
    rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]

lemma dir_close {w v : ℂ} (hv : ‖v‖ = 1) :
    6 * ‖v-direction w‖ ≤ 2 * ‖w-6*v‖ := by
  have h : ‖6*v‖ = 6 := by rw [norm_mul,hv]; norm_num
  have h' := abs_norm_sub_norm_le w (6*v)
  rw [h] at h'
  have g : ‖w-6*direction w‖ = |‖w‖-6| := by
    rw [show w-6*direction w = (↑(‖w‖-6 : ℝ) : ℂ)*direction w by
      rw [Complex.ofReal_sub,sub_mul,scale_dir]; norm_num,
      norm_mul,dir_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hd := norm_sub_le_norm_sub_add_norm_sub (6*v) w (6*direction w)
  rw [norm_sub_rev _ w,g,← mul_sub,norm_mul] at hd
  norm_num at hd
  linarith

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane} (s : Stars P q y)

def spoke (i : I) (k : Fin 6) := Z aLJ (y (Labels.nb s.f i k)-y i)
def axis (i : I) := ∑ k, conj (root k) * spoke s i k
def frame (z : Flag I) := direction (axis s z.1) * root z.2
def turnError (z w : Flag I) := conj (frame s z) * frame s w - 1
def vector (z w : Flag I) := conj (frame s z) * Z aLJ (y w.1-y z.1)
def shiftError (z : Flag I) (l : List (Fin 6)) :=
  vector s z (walk s l z) - coord (endpoint l)

lemma frame_unit (z) : ‖frame s z‖ = 1 := by rw [frame,norm_mul,dir_norm,root_norm,one_mul]

lemma frame_turn (z : Flag I) (k : Fin 6) :
    frame s (Labels.turn k z) = frame s z * root k := by
  change direction (axis s z.1) * root (z.2+k) = _
  rw [root_add,← mul_assoc]; rfl

lemma frame_conj (z : Flag I) : conj (frame s z)*frame s z = 1 := conj_unit (frame_unit s z)

lemma vector_norm (z w : Flag I) : ‖vector s z w‖ = length y z.1 w.1 := by
  rw [vector,norm_mul,RCLike.norm_conj,frame_unit,one_mul,Z_norm aLJ_pos]; rfl

lemma turn_norm (z w : Flag I) : ‖turnError s z w‖ = ‖frame s w-frame s z‖ :=
  unit_sub (frame_unit s z) _

lemma turn_comp (z w u : Flag I) : turnError s z u =
    turnError s z w + turnError s w u + turnError s z w * turnError s w u := by
  unfold turnError
  linear_combination -conj (frame s z) * frame s u * frame_conj s w

lemma vector_comp (z w u : Flag I) : vector s z u =
    vector s z w + (1+turnError s z w) * vector s w u := by
  have h : Z aLJ (y u.1-y z.1) = Z aLJ (y w.1-y z.1)+Z aLJ (y u.1-y w.1) := by
    rw [Z_sub,Z_sub,Z_sub]; ring
  rw [vector,vector,vector,h,turnError]
  linear_combination -conj (frame s z) * Z aLJ (y u.1-y w.1) * frame_conj s w

lemma edge (z : Flag I) (k : Fin 6) :
    vector s z (roll s k z) = root k * (conj (frame s (Labels.turn k z)) * spoke s z.1 (z.2+k)) := by
  rw [frame_turn,map_mul,vector]
  change conj (frame s z)*spoke s z.1 (z.2+k) = _
  linear_combination -conj (frame s z) * spoke s z.1 (z.2+k) * conj_unit (root_norm k)

end LJ.Exp.Atlas
