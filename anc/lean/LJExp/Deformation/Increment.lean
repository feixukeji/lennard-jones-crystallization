import LJExp.Deformation.Region

/-! # Changes of energy and of the midpoint gap on a pinned set -/

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {M : ℕ} [NeZero M] {m n κ β ℓ A B δ : ℝ} {χ : ℝ → ℝ}
  {P Q : Tor M → Prop} [DecidablePred P] {p : Tor M → Plane}

def change (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (Q : Tor M → Prop) (p : Tor M → Plane) (v : NZ) (i : Tor M) :=
  if Q i ∧ Q (i+offset M v.1) then
    shift (Wz m n χ κ β) (triPoint ℓ v.1) (diff p v.1 i)
  else 0

def total (g : NZ → Tor M → Plane → ℝ) (u : Tor M → Plane) :=
  1/2 * ∑ v ∈ cut M, ∑ i, g v i (diff u v.1 i)

lemma shifted_eq (hp : ∀ i, P i → Q i) (p : Tor M → Plane)
    (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (x : Field P) :
    shiftedEnergy m n χ κ β ℓ P Q p x =
      cutEnergy m n χ κ β ℓ P (holes P Q) x +
      total (change m n χ κ β ℓ Q p) (extend P x) := by
  rw [shiftedEnergy,holes_eq P Q hp,total,sum_comm (s := cut M),← mul_add]
  simp only [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  unfold change
  split <;> simp [shift]

variable {g : NZ → Tor M → Plane → ℝ}

lemma total_bounds (hn : 2 < n) (hb : 0 ≤ B)
    (hg : ∀ v ∈ cut M, ∀ i, P i ∨ P (i+offset M v.1) →
      Control (g v i) (B * Vibration.wt n v))
    (h0 : ∀ v i, g v i 0 = 0) (x y : Field P) :
    let F := fun w => total g (extend P w)
    |F y| ≤ B * weightSum n * gradSq (extend P y) ∧
    |F (x+y) + F (x-y) - 2*F x| ≤ B * weightSum n * gradSq (extend P y) := by
  intro F
  let b := fun (v : NZ) (i : Tor M) => B * Vibration.wt n v * ‖diff (extend P y) v.1 i‖^2
  have b0 (v i) : 0 ≤ b v i := mul_nonneg (mul_nonneg hb (wt_pos _ _).le) (sq_nonneg _)
  have hs : ∑ v ∈ cut M, ∑ i, b v i ≤ B * weightSum n * gradSq (extend P y) := by
    simpa only [b,mul_assoc,mul_sum] using mul_le_mul_of_nonneg_left
      (weighted_le hn (cut M) (extend P y)) hb
  let E := fun (w : Field P) v i => g v i (diff (extend P w) v.1 i)
  have ez (v : NZ) (i : Tor M) (h : ¬ (P i ∨ P (i+offset M v.1))) (w : Field P) :
      E w v i = 0 := by
    simp only [E,diff,extend_out P w _ (not_or.mp h).1,extend_out P w _ (not_or.mp h).2,
      sub_self,h0]
  have sum_est (f : NZ → Tor M → ℝ) (h : ∀ v ∈ cut M, ∀ i, |f v i| ≤ 2*b v i) :
      |1/2 * ∑ v ∈ cut M, ∑ i, f v i| ≤ B * weightSum n * gradSq (extend P y) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine le_trans ?_ hs
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => by linarith only [h v hv i]
  constructor
  · apply sum_est (E y)
    intro v hv i
    by_cases a : P i ∨ P (i+offset M v.1)
    · exact ((hg v hv i a).1 _).trans (le_mul_of_one_le_left (b0 v i) (by norm_num))
    rw [ez v i a,abs_zero]; exact mul_nonneg (by norm_num) (b0 _ _)
  have h := sum_est (fun v i => E (x+y) v i + E (x-y) v i - 2*E x v i) (by
    intro v hv i
    by_cases a : P i ∨ P (i+offset M v.1)
    · have e₁ : diff (extend P (x+y)) v.1 i =
          diff (extend P x) v.1 i + diff (extend P y) v.1 i := by
        rw [extend_add]; simp only [diff,Pi.add_apply]; abel
      have e₂ : diff (extend P (x-y)) v.1 i =
          diff (extend P x) v.1 i - diff (extend P y) v.1 i := by
        rw [extend_sub]; simp only [diff,Pi.sub_apply]; abel
      simp only [E,e₁,e₂]
      exact ((hg v hv i a).2.1 _ _).trans_eq (by unfold b; ring)
    simp only [ez v i a,mul_zero,add_zero,sub_zero,abs_zero]
    exact mul_nonneg (by norm_num) (b0 _ _))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  convert h using 2
  unfold F total E
  ring

lemma total_cont (hg : ∀ v ∈ cut M, ∀ i, P i ∨ P (i+offset M v.1) → Continuous (g v i)) :
    Continuous (fun x => total g (extend P x)) := by
  unfold total
  refine continuous_const.mul (continuous_finsetSum _ fun v hv => continuous_finsetSum _ fun i _ => ?_)
  by_cases a : P i ∨ P (i+offset M v.1)
  · exact (hg v hv i a).comp ((show Continuous fun u : Tor M → Plane => diff u v.1 i by
      unfold diff; fun_prop).comp (extend_cont P))
  simp only [diff,extend_out P _ _ (not_or.mp a).1,extend_out P _ _ (not_or.mp a).2]
  exact continuous_const

lemma Control.cont {f : Plane → ℝ} (h : Control f B) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : Plane => B * (‖y‖+‖y-x‖)*‖y-x‖ := by fun_prop
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => h.2.2 y x)
    (by simpa using hc.tendsto x)

omit [NeZero M] in
lemma change_zero (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (Q : Tor M → Prop) (p : Tor M → Plane)
    (v i) : change m n χ κ β ℓ Q p v i 0 = 0 := by
  unfold change
  split
  · rw [shift,Pi.sub_apply,Pinned.W_zero,Pinned.W_zero,sub_zero]
  · rfl

omit [NeZero M] [DecidablePred P] in
lemma change_control (hA : 0 < A) (hd : 0 < δ) (hδ : δ ≤ ℓ/2)
    (sm : smallOn P Q p δ)
    (hc : ∀ v : NZ, ∀ a : Plane, ‖a‖ ≤ ℓ * rad v / 2 →
      Control (shift (Wz m n χ κ β) (triPoint ℓ v.1) a) (A * Vibration.wt n v * (‖a‖/rad v)))
    (v : NZ) (hv : v ∈ cut M) (i) (hi : P i ∨ P (i+offset M v.1)) :
    Control (change m n χ κ β ℓ Q p v i) (A*δ * Vibration.wt n v) := by
  have hw := wt_pos n v
  unfold change
  split
  · rename_i h
    have e := sm v hv i h.1 h.2 hi
    have hr := rad_pos v
    apply (hc v _ (e.trans (by linarith only [mul_le_mul_of_nonneg_right hδ hr.le]))).mono
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr e)
      (mul_pos hA hw).le).trans_eq (by ring)
  simp only [Control,Pi.zero_apply,mul_zero,sub_zero,add_zero,abs_zero]
  exact ⟨fun _ => by positivity,fun _ _ => by positivity,fun _ _ => by positivity⟩

end LJ.Exp.Deformation
