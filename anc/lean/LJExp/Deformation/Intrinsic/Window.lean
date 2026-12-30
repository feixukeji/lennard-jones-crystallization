import LJExp.Deformation.Intrinsic.Transport

/-! # Intrinsic fields on the periodic averaging windows -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ LJ.Low Vibration
open Labels (Flag Stars)
open Gap (move walk path anchor depth seam box_path anchor_len walk_append)

variable {I : Type} {y u : I → Plane} {P K : I → Prop} {q R : ℝ}
  {M N : ℕ} [NeZero M] {s : Stars (Gap.far K y R) q y}

def window (s : Stars P q y) (u : I → Plane) (z : Flag I) (v : Site) (i : Tor M) :=
  step s u (move s (anchor i) z) v

lemma failure_le (hR : 4*(depth M N:ℝ) ≤ R) (hq : 0 < q)
    (hd : 16*q*(depth M N:ℝ)^2 ≤ 1/2)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    (z : Flag I) (i : Tor M) {v w : Site} (hv : v ∈ Gap.box N) (hw : w ∈ Gap.box N)
    (ht : v+w ∈ Gap.box N) :
    let r := move s (anchor i) z
    let a := step s u (move s v r) w
    let b := step s u (move s (anchor (i+offset M v)) z) w
    ‖Gap.failure (window s u z) v w i‖^2 ≤ 2 * seam v i * (‖a‖^2 + ‖b‖^2) := by
  intro r a b
  have h₁ := box_path hv
  have h₂ := box_path hw
  have h₃ := box_path ht
  have hi := anchor_len i
  have hi' := anchor_len (i+offset M v)
  have e₁ := read_eq (s := s) hR hq hd hs hu z
    (l := path (v+w) ++ path (anchor i)) (t := path w ++ path v ++ path (anchor i))
    (by simp only [List.length_append,depth]; omega)
    (by simp only [List.length_append,depth]; omega)
    (by simp only [Gap.end_append,Gap.path_end]; abel)
  simp only [walk_append] at e₁
  have e₂ : Gap.failure (window s u z) v w i = a-b := by
    unfold Gap.failure window a b r step Gap.move
    rw [e₁]
    abel
  rw [e₂,Gap.seam]
  split
  · rename_i he'
    have e₃ := read_eq (s := s) hR hq hd hs hu z
      (l := path v ++ path (anchor i)) (t := path (anchor (i+offset M v)))
      (by rw [List.length_append,depth]; omega) (by unfold depth; omega)
      (by simp only [Gap.end_append,Gap.path_end,he']; abel)
    have e₄ := read_eq (s := s) hR hq hd hs hu z
      (l := path w ++ path v ++ path (anchor i)) (t := path w ++ path (anchor (i+offset M v)))
      (by simp only [List.length_append,depth]; omega)
      (by rw [List.length_append,depth]; omega)
      (by simp only [Gap.end_append,Gap.path_end,he']; abel)
    simp only [walk_append] at e₃ e₄
    have e : a = b := congrArg₂ (· - ·) e₄ e₃
    simp [e]
  rw [mul_one]
  exact norm_sq_sub_le _ _

def wrap (N : ℕ) := ∑ v ∈ Gap.box N, ∑ w ∈ Gap.box N, if v+w ∈ Gap.box N then
  32 * ‖triPoint 1 v‖ * ((path w).length:ℝ) ^ 2 else (0:ℝ)

theorem window_cost [Fintype I] (hR : 4*(depth M N:ℝ) ≤ R) (hq : 0 < q)
    (hd : 16*q*(depth M N:ℝ)^2 ≤ 1/2)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u) :
    (∑ i : Tor M, ∑ z : Flag I, Gap.cost N (window s u z) i) ≤
      wrap N * M * gradient s u := by
  have hcost (w : Site) (f : Equiv.Perm (Flag I)) :
      ∑ z, ‖step s u (f z) w‖^2 ≤ ((path w).length:ℝ)^2 * gradient s u :=
    (Equiv.sum_comp f (fun z => ‖step s u z w‖^2)).trans_le (walk_bound s u (path w))
  let D := fun (i : Tor M) (v w : Site) =>
    4 * seam v i * (((path w).length:ℝ)^2 * gradient s u)
  have hi (i : Tor M) : ∑ z : Flag I, Gap.cost N (window s u z) i ≤
      ∑ v ∈ Gap.box N, ∑ w ∈ Gap.box N, if v+w ∈ Gap.box N then D i v w else 0 := by
    unfold Gap.cost
    rw [sum_comm]
    refine sum_le_sum fun v hv => ?_
    rw [sum_comm]
    refine sum_le_sum fun w hw => ?_
    split
    · rename_i ht
      refine (sum_le_sum (s := univ) fun z _ => failure_le (s := s) hR hq hd hs hu z i hv hw ht).trans ?_
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add
        (hcost w ((move s (anchor i)).trans (move s v)))
        (hcost w (move s (anchor (i+offset M v))))) (mul_nonneg (by norm_num) (Gap.seam_nn v i))).trans_eq
        (by unfold D; ring)
    · simp
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_comm,wrap,sum_mul,sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [sum_comm,sum_mul,sum_mul]
  refine sum_le_sum fun w hw => ?_
  by_cases ht : v+w ∈ Gap.box N
  · simp only [ite_eq_left ht,D,← sum_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Gap.seam_le (M := M) v)
      (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg (sq_nonneg _) (gradient_nn s u))).trans_eq (by ring)
  · simp [ht]

def harmonic [Fintype I] (m n ℓ : ℝ) (s : Stars P q y) (bonds : Flag I → Finset NZ)
    (u : I → Plane) := ∑ z, ∑ v ∈ bonds z, Q m n ℓ v (step s u z v.1)

omit [NeZero M] in
lemma sum_augmented [Fintype I] (hR : 4*(depth M N:ℝ) ≤ R) (hq : 0 < q)
    (hd : 16*q*(depth M N:ℝ)^2 ≤ 1/2)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hu : Labels.Locked K u)
    (m n ℓ c : ℝ) (i : Tor M) :
    (∑ z, Gap.augmented m n ℓ N c (Gap.atSite (window s u z) i)) =
      harmonic m n ℓ s (fun _ => cut N) u - 6*c*gradient s u := by
  have hD : 2 < depth M N := by unfold Gap.depth; omega
  rw [show (fun z => Gap.augmented m n ℓ N c (Gap.atSite (window s u z) i)) =
      fun z => Gap.augmented m n ℓ N c (step s u (move s (anchor i) z)) from rfl,
    Equiv.sum_comp (move s (anchor i)) (fun z => Gap.augmented m n ℓ N c (step s u z))]
  simp only [Gap.augmented,sum_sub_distrib,sum_add_distrib,← mul_sum,
    wedge_sum hR hq hd hD hs hu,units,harmonic,Gap.elastic]
  ring

end LJ.Exp.Deformation.Intrinsic
