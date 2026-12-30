import LJExp.Deformation.Increment

/-! # The interior correction in the torus integral -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {M : ℕ} [NeZero M] {m n κ β ℓ A B c δ : ℝ} {χ : ℝ → ℝ}
  {P Q : Tor M → Prop} [DecidablePred P] {p : Tor M → Plane}

def inside (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) (x : Field P) :=
  total (change m n χ κ β ℓ P p) (extend P x)

lemma inside_take (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (P : Tor M → Prop)
    [DecidablePred P] (p u : Tor M → Plane) :
    inside m n χ κ β ℓ P p (take P 0 u) = total (change m n χ κ β ℓ P p) u := by
  unfold inside total
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  unfold change
  split
  · rename_i h
    simp only [diff,extend_in P _ _ h.1,extend_in P _ _ h.2,take,add_zero]
  rfl

omit [NeZero M] [DecidablePred P] in
lemma inside_small (hp : ∀ i, P i → Q i) (sm : smallOn P Q p δ) : smallOn P P p δ :=
  fun v hv i a b => sm v hv i (hp i a) (hp _ b)

lemma inside_face (hp : ∀ i, P i → Q i) (hb : 0 ≤ B)
    (hc : ∀ v ∈ cut M, ∀ i, P i ∨ P (i+offset M v.1) →
      Control (change m n χ κ β ℓ Q p v i) (B * Vibration.wt n v)) (x : Field P) :
    inside m n χ κ β ℓ P p x -
        total (change m n χ κ β ℓ Q p) (extend P x) ≤ face P n B x := by
  rw [inside,total,total,← mul_sub]
  simp only [face,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun v hv => sum_le_sum fun i _ => ?_
  let j := i + offset M v.1
  let u := extend P x
  by_cases h : P i ↔ P j
  · rw [jump,ite_eq_left h]
    by_cases hi : P i
    · have hj : P (i+offset M v.1) := h.mp hi
      simp only [change,hi,hj,hp _ hi,hp _ hj,and_self,ite_true,sub_self,mul_zero,zero_mul,le_refl]
    · have hj := mt h.mpr hi
      rw [diff,extend_out P x _ hi,extend_out P x _ hj,sub_self,change_zero,change_zero]
      simp
  have h' : P i ∨ P j := by tauto
  have z : change m n χ κ β ℓ P p v i = 0 := ite_eq_right (by change ¬(P i ∧ P j); tauto)
  rw [z,Pi.zero_apply,jump,ite_eq_right h,mul_one]
  have h₁ := (abs_le.mp ((hc v hv i h').1 (u j-u i))).1
  have h₂ := mul_le_mul_of_nonneg_left (norm_sq_sub_le (u j) (u i))
    (mul_nonneg hb (wt_pos n v).le)
  change 1/2 * (0-change _ _ _ _ _ _ Q p v i (u j-u i)) ≤
    B * Vibration.wt n v * (‖u i‖^2+‖u j‖^2)
  linarith only [h₁,h₂]

variable {g : NZ → Tor M → Plane → ℝ}

lemma total_integrable {T : (Tor M → Plane) → ℝ} (h : Moments T A)
    (hb : 0 ≤ B)
    (hc : ∀ v ∈ cut M, ∀ i, Control (g v i) (B * Vibration.wt n v)) :
    Integrable (total g) (Pinned.density T) := by
  refine (integrable_finsetSum (cut M) fun v hv => integrable_finsetSum univ fun i _ => ?_).const_mul
    (1/2:ℝ)
  have h₁ := ((h.site (i+offset M v.1)).int.add (h.site i).int).const_mul (2*B*Vibration.wt n v)
  have h₂ : Continuous fun u : Tor M → Plane => g v i (diff u v.1 i) :=
    (hc v hv i).cont.comp (show Continuous fun u : Tor M → Plane => diff u v.1 i by
      unfold diff; fun_prop)
  refine h₁.mono' h₂.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact ((hc v hv i).1 _).trans ((mul_le_mul_of_nonneg_left
    (norm_sq_sub_le (u (i+offset M v.1)) (u i)) (mul_nonneg hb (wt_pos _ _).le)).trans_eq
      (by simp only [Pi.add_apply]; ring))

omit [NeZero M] in
lemma inside_control (hA : 0 < A) (hd : 0 < δ) (hδ : δ ≤ ℓ/2)
    (sm : smallOn P P p δ)
    (hc : ∀ v : NZ, ∀ a : Plane, ‖a‖ ≤ ℓ * rad v / 2 →
      Control (shift (Wz m n χ κ β) (triPoint ℓ v.1) a) (A * Vibration.wt n v * (‖a‖/rad v)))
    (v : NZ) (hv : v ∈ cut M) (i) :
    Control (change m n χ κ β ℓ P p v i) (A*δ * Vibration.wt n v) ∧
    Control (change m n χ κ β ℓ P p v i) (A*‖diff p v.1 i‖ * Vibration.wt n v) := by
  have hw := wt_pos n v
  by_cases a : P i ∧ P (i+offset M v.1)
  · refine ⟨change_control hA hd hδ sm hc v hv i (Or.inl a.1),?_⟩
    have e := sm v hv i a.1 a.2 (Or.inl a.1)
    have hr := rad_pos v
    rw [change,ite_eq_left a]
    apply (hc v _ (e.trans (by linarith only [mul_le_mul_of_nonneg_right hδ hr.le]))).mono
    exact (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (rad_one v))
      (mul_pos hA hw).le).trans_eq (by ring)
  rw [change,ite_eq_right a]
  have z {B : ℝ} (hb : 0 ≤ B) : Control 0 B := by
    simp only [Control,Pi.zero_apply,mul_zero,sub_zero,add_zero,abs_zero]
    exact ⟨fun _ => by positivity,fun _ _ => by positivity,fun _ _ => by positivity⟩
  exact ⟨z (by positivity),z (by positivity)⟩

def sigma (A : ℝ) (p : Tor M → Plane) (v : NZ) (i : Tor M) := A*‖diff p v.1 i‖

lemma oscillation (hn : 2 < n) (hA : 0 < A) (hd : 0 < δ)
    (he : A*δ * weightSum n ≤ c/8)
    (hc : ∀ v ∈ cut M, ∀ i, Control (g v i) (A*δ * Vibration.wt n v) ∧
      Control (g v i) (A*‖diff p v.1 i‖ * Vibration.wt n v))
    (x y : Tor M → Plane) :
    total g y - total g x ≤ c/8 * gradSq (x-y) + pairTerm n (sigma A p) y (x-y) := by
  have hw : A*δ * (∑ v ∈ cut M, ∑ i, Vibration.wt n v * ‖diff (x-y) v.1 i‖^2) ≤
      c/8 * gradSq (x-y) := (mul_le_mul_of_nonneg_left (weighted_le hn (cut M) (x-y)) (mul_pos hA hd).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (gradSq_nonneg _))
  refine le_trans ?_ (add_le_add hw le_rfl)
  rw [total,total,← mul_sub]
  simp only [pairTerm,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v hv => sum_le_sum fun i _ => ?_
  let u := diff y v.1 i
  let w := diff x v.1 i
  let b := A*‖diff p v.1 i‖
  have hw' := wt_pos n v
  have hb : 0 ≤ b := by unfold b; positivity
  have e : ‖diff (x-y) v.1 i‖ = ‖u-w‖ := by
    rw [norm_sub_rev u]; congr 1; simp only [w,u,diff,Pi.sub_apply]; abel
  rw [e]
  change 1/2 * (g v i u - g v i w) ≤ A*δ*(Vibration.wt n v*‖u-w‖^2) +
    Vibration.wt n v*(b*‖u‖*‖u-w‖)
  have aux (d : ℝ) (h : Control (g v i) (d*Vibration.wt n v)) :=
    (le_abs_self _).trans (h.2.2 u w)
  have h1 := mul_nonneg hw'.le (sq_nonneg ‖u-w‖)
  have h2 := mul_nonneg hw'.le (mul_nonneg (norm_nonneg u) (norm_nonneg (u-w)))
  rcases le_total b (A*δ) with h|h
  · linarith only [aux b (hc v hv i).2,mul_le_mul_of_nonneg_right h h1,
      mul_nonneg hb h2,mul_nonneg (mul_pos hA hd).le h1]
  · linarith only [aux _ (hc v hv i).1,mul_le_mul_of_nonneg_right h h2,
      mul_nonneg hb h2,mul_nonneg (mul_pos hA hd).le h1]

lemma sigma_cost (hn : 2 < n) (p : Tor M → Plane) (A : ℝ) :
    squareCost n (sigma A p) ≤ A^2 * weightSum n * gradSq p := by
  simpa only [squareCost,sigma,mul_pow,mul_left_comm (Vibration.wt n _) (A^2),← mul_sum,mul_assoc]
    using mul_le_mul_of_nonneg_left (weighted_le hn (cut M) p) (sq_nonneg A)

end LJ.Exp.Deformation
