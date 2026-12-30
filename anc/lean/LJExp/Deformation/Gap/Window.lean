import LJExp.Deformation.Gap.Increments

/-! # Local windows and the cost of wrapping them periodically

For each flag take a square of translated flags. Inside the square
concatenation is exact on all displacements. Across one of its seams
the discrepancy is the difference of two increments of the same length.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open Labels (Flag Stars near)

variable {I : Type} {u y : I → Plane} {K : I → Prop} {q ε : ℝ} {M N L : ℕ} [NeZero M]

def depth (M N : ℕ) := 4*(M+N+1)

lemma box_path {v : Site} (hv : v ∈ box N) : (path v).length ≤ 2*N := by
  apply (path_len _).trans
  rw [mem_box] at hv
  unfold Local.hd
  omega

def anchor (i : Tor M) : Site := (i.1.val,i.2.val)

lemma anchor_len (i : Tor M) : (path (anchor i)).length ≤ 2*M := by
  apply box_path
  rw [mem_box]
  have := i.1.val_lt
  have := i.2.val_lt
  simp only [anchor]
  omega

private lemma val_shift (j : ZMod M) (t : ℤ) (h : Vibration.inside j t) :
    ((j + (t : ZMod M)).val : ℤ) = j.val + t := by
  let r := ((j.val : ℤ) + t).toNat
  have he : (r : ℤ) = (j.val : ℤ) + t := Int.toNat_of_nonneg h.1
  have hr : r < M := by exact_mod_cast (show (r : ℤ) < M by rw [he]; exact h.2)
  have hc : (r : ZMod M) = (j.val : ZMod M) + (t : ZMod M) := by
    exact_mod_cast congrArg (fun a : ℤ => (a : ZMod M)) he
  rw [ZMod.natCast_zmod_val] at hc
  rw [← hc, ZMod.val_natCast_of_lt hr, he]

def seam (v : Site) (i : Tor M) :=
  if anchor (i+offset M v) = anchor i + v then (0:ℝ) else 1

omit [NeZero M] in
lemma seam_nn (v : Site) (i : Tor M) : 0 ≤ seam v i := by unfold seam; split <;> norm_num

lemma seam_le (v : Site) : ∑ i : Tor M, seam v i ≤ 8*M*‖triPoint 1 v‖ := by
  by_cases hv : v = 0
  · subst v
    simp only [seam,show offset M 0 = 0 by ext <;> simp [offset],add_zero,ite_true,sum_const_zero]
    positivity
  refine le_trans ?_ (seam_sum M ⟨v,hv⟩)
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i h
    unfold seam
    rw [ite_eq_left (show anchor (i+offset M v) = anchor i + v from
      Prod.ext (val_shift i.1 _ h.2.1) (val_shift i.2 _ h.2.2))]
  unfold seam; split <;> norm_num

lemma locked_far (hu : Labels.Locked K u) : Labels.Locked (far K y (8*L)) u := by
  intro i hi
  apply hu
  by_contra he
  exact hi (Labels.center_near he (by positivity))

def patch (s : Stars K q y) (u : I → Plane) (U : Rotation) (z : Flag I)
    (v : Site) (i : Tor M) := U.symm (inc s u (move s (anchor i) z) v)

lemma endpoint_eq {s : System K y q L} {z : Flag I} {U : Rotation}
    (ha : near y K (4*L) z.1 → aligned s z U ε) (he : ε ≤ 1/10)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    {l t : List (Fin 6)} (hl : l.length ≤ L) (ht : t.length ≤ L)
    (heq : endpoint l = endpoint t) : u (walk s l z).1 = u (walk s t z).1 := by
  by_cases hn : near y K (4*L) z.1
  · exact congrArg u ((ha hn).unique he hs hl ht heq)
  rw [far_zero s hu hn hl,far_zero s hu hn ht]

variable {s : System K y q (depth M N)} {U : Flag I → Rotation}

lemma failure_eq (ha : ∀ z : Flag I, near y K (4*depth M N) z.1 → aligned s z (U z) ε)
    (he : ε ≤ 1/10) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    (z : Flag I) (i : Tor M) {v w : Site} (hv : v ∈ box N) (hw : w ∈ box N)
    (ht : v+w ∈ box N) :
    let r := move s (anchor i) z
    let a := inc s u (move s v r) w
    let b := inc s u (move s (anchor (i+offset M v)) z) w
    ‖failure (patch s u (U z) z) v w i‖^2 ≤ 2 * seam v i * (‖a‖^2 + ‖b‖^2) := by
  intro r a b
  have e₁ := endpoint_eq (ha z) he hs hu
    (l := path (v+w) ++ path (anchor i)) (t := path w ++ path v ++ path (anchor i))
    (by simp only [List.length_append,depth]; have := box_path ht; have := anchor_len i; omega)
    (by simp only [List.length_append,depth]; have := box_path hv; have := box_path hw
        have := anchor_len i; omega)
    (by simp only [end_append,path_end]; abel)
  simp only [walk_append] at e₁
  have e₂ : failure (patch s u (U z) z) v w i = (U z).symm (a-b) := by
    simp only [failure,patch,← map_add,← map_sub]
    congr 1
    unfold a b r inc move
    rw [e₁]
    abel
  rw [e₂,LinearIsometryEquiv.norm_map,seam]
  split
  · rename_i he'
    have e₃ := endpoint_eq (ha z) he hs hu
      (l := path v ++ path (anchor i)) (t := path (anchor (i+offset M v)))
      (by rw [List.length_append,depth]; have := box_path hv; have := anchor_len i; omega)
      ((anchor_len _).trans (by unfold depth; omega))
      (by rw [end_append,path_end,path_end,path_end,he',add_comm])
    have e₄ := endpoint_eq (ha z) he hs hu
      (l := path w ++ path v ++ path (anchor i)) (t := path w ++ path (anchor (i+offset M v)))
      (by simp only [List.length_append,depth]; have := box_path hv; have := box_path hw
          have := anchor_len i; omega)
      (by rw [List.length_append,depth]; have := box_path hw
          have := anchor_len (i+offset M v); omega)
      (by simp only [end_append,path_end,he']; abel)
    simp only [walk_append] at e₃ e₄
    have e : a = b := congrArg₂ (· - ·) e₄ e₃
    simp [e]
  rw [mul_one]
  exact norm_sq_sub_le _ _

def wrapCost (N : ℕ) := ∑ v ∈ box N, ∑ w ∈ box N, if v+w ∈ box N then
    32 * ‖triPoint 1 v‖ * pathCost (path w) else 0

theorem window_cost [Fintype I]
    (ha : ∀ z : Flag I, near y K (4*depth M N) z.1 → aligned s z (U z) ε)
    (he : ε ≤ 1/10) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u) :
    (∑ i : Tor M, ∑ z : Flag I, cost N (patch s u (U z) z) i) ≤
      wrapCost N * M * shortSq y u := by
  have hcost (w : Site) (f : Equiv.Perm (Flag I)) :
      ∑ z, ‖inc s u (f z) w‖^2 ≤ pathCost (path w) * shortSq y u :=
    (Equiv.sum_comp f (fun z => ‖inc s u z w‖^2)).trans_le (inc_energy s (locked_far hu) w)
  let D := fun (i : Tor M) (v w : Site) =>
    4 * seam v i * (pathCost (path w) * shortSq y u)
  have hi (i : Tor M) : ∑ z : Flag I, cost N (patch s u (U z) z) i ≤
      ∑ v ∈ box N, ∑ w ∈ box N, if v+w ∈ box N then D i v w else 0 := by
    unfold cost
    rw [sum_comm]
    refine sum_le_sum fun v hv => ?_
    rw [sum_comm]
    refine sum_le_sum fun w hw => ?_
    split
    · rename_i ht
      refine (sum_le_sum (s := univ) fun z _ => failure_eq ha he hs hu z i hv hw ht).trans ?_
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add
        (hcost w ((move s (anchor i)).trans (move s v)))
        (hcost w (move s (anchor (i+offset M v))))) (mul_nonneg (by norm_num) (seam_nn v i))).trans_eq
        (by unfold D; ring)
    · simp
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_comm,wrapCost,sum_mul,sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [sum_comm,sum_mul,sum_mul]
  refine sum_le_sum fun w hw => ?_
  by_cases ht : v+w ∈ box N
  · simp only [ite_eq_left ht,D,← sum_mul,← mul_sum]
    have hp : 0 ≤ pathCost (path w) := by
      have h (l : List (Fin 6)) : 0 ≤ pathCost l := by
        induction l with
        | nil => exact le_rfl
        | cons _ _ ih => rw [pathCost]; positivity
      exact h _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (seam_le (M := M) v)
      (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg hp (shortSq_nn y u))).trans_eq (by ring)
  · simp [ht]

end LJ.Exp.Deformation.Gap
