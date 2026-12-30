import LJExp.Deformation.Interior

/-! # Cancellation of the interior stress with arbitrary values at pins

The zero extension is used only in the linear pairing. Each bond where
the two extensions disagree either has no free end or crosses the cut.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {M : ℕ} [NeZero M] {m n κ β ℓ A δ : ℝ} {χ : ℝ → ℝ}
  {P : Tor M → Prop} [DecidablePred P] {p : Tor M → Plane}

def masked (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) :=
  extend P (take P 0 p)

omit [NeZero M] in
lemma masked_in {i : Tor M} (h : P i) : masked P p i = p i := by
  rw [masked,extend_in P _ i h,take,add_zero]

omit [NeZero M] in
lemma masked_out {i : Tor M} (h : ¬P i) : masked P p i = 0 := extend_out _ _ _ h

lemma masked_grad (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) :
    gradSq (masked P p) ≤ 2 * gradSq p + 16 * pinCost P p := by
  let q := p - masked P p
  have eq : massSq q = pinCost P p := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : P i
    · simp [q,masked_in hi,hi]
    simp [q,masked_out hi,hi]
  have h (v : Low.Site) : ∑ i, ‖diff (masked P p) v i‖^2 ≤
      2 * ((∑ i, ‖diff p v i‖^2) + ∑ i, ‖diff q v i‖^2) := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show diff (masked P p) v i = diff p v i - diff q v i by
      simp only [diff,q,Pi.sub_apply]; abel]
    exact norm_sq_sub_le _ _
  have hq := Reference.grad_le q
  rw [eq] at hq
  unfold gradSq at *
  linarith only [h (1,0),h (0,1),hq]

def tau (A : ℝ) (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane)
    (v : NZ) (i : Tor M) :=
  √(4*A*(‖diff (masked P p) v.1 i‖^2 + jump P i (i+offset M v.1)))

omit [NeZero M] in
lemma tau_sq (ha : 0 < A) (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane)
    (v : NZ) (i : Tor M) :
    tau A P p v i ^ 2 =
      4*A*(‖diff (masked P p) v.1 i‖^2 + jump P i (i+offset M v.1)) := by
  have := jump_nonneg P i (i+offset M v.1)
  exact Real.sq_sqrt (by positivity)

lemma tau_cost (hn : 2 < n) (ha : 0 < A) (P : Tor M → Prop) [DecidablePred P]
    (p : Tor M → Plane) :
    squareCost n (tau A P p) ≤ 4*A*weightSum n *
      (2*gradSq p + 16*pinCost P p + boundary P) := by
  have e : squareCost n (tau A P p) =
      4*A*((∑ v ∈ cut M, ∑ i, Vibration.wt n v * ‖diff (masked P p) v.1 i‖^2) +
        crossing P n) := by
    simp only [squareCost,tau_sq ha,crossing,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,mul_assoc (4*A),mul_add (weightSum n)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (crossing_le P hn)) (by positivity)
  exact (weighted_le hn _ _).trans (mul_le_mul_of_nonneg_left (masked_grad P p) (weightSum_nonneg n))

private lemma linear_bound {L : Plane →ₗ[ℝ] ℝ} {B : ℝ} (hb : 0 ≤ B) (hl : 0 < ℓ)
    {v : NZ} (h : ∀ a : Plane, ‖a‖ ≤ ℓ * rad v / 2 →
      |L a| ≤ B * (‖a‖/rad v + 2*(‖a‖/rad v)^2)) (a : Plane) :
    |L a| ≤ 3 * B * ‖a‖ := by
  let b := min 1 (ℓ/2) / (‖a‖+1)
  have hb' : 0 < b := by unfold b; positivity
  have hr := rad_one v
  have e : ‖b • a‖ = b * ‖a‖ := by rw [norm_smul,Real.norm_of_nonneg hb'.le]
  have he : b * ‖a‖ ≤ min 1 (ℓ/2) := by
    unfold b; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₁ := h (b • a) (by rw [e]; nlinarith [(le_min_iff.mp he).2])
  have h₂ := (div_le_self (norm_nonneg (b • a)) hr).trans_eq e
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hb'] at h₁
  have h₃ : (‖b • a‖/rad v)^2 ≤ b*‖a‖ :=
    (pow_le_of_le_one (by have := rad_pos v; positivity) (h₂.trans (le_min_iff.mp he).1)
      (by norm_num : (2:ℕ) ≠ 0)).trans h₂
  refine le_of_mul_le_mul_left (h₁.trans ?_) hb'
  linarith only [mul_le_mul_of_nonneg_left h₂ hb,mul_le_mul_of_nonneg_left h₃ hb]

lemma stress_estimate (hA : 0 < A) (hl : 0 < ℓ) (hδ : δ ≤ ℓ/2) (sm : smallOn P P p δ)
    (L : NZ → Plane → Plane →ₗ[ℝ] ℝ)
    (hr : ∀ v : NZ, ∀ a : Plane, ‖a‖ ≤ ℓ * rad v / 2 →
        let F := shift (Wz m n χ κ β) (triPoint ℓ v.1) a
        Control F (A * Vibration.wt n v * (‖a‖/rad v)) ∧
        ∀ x, |F x - L v x a| ≤ 2*A*Vibration.wt n v*(‖a‖/rad v)^2*‖x‖^2)
    (u : Tor M → Plane) :
    stress (fun v x => (1/2:ℝ) • L v x) (masked P p) u ≤
      inside m n χ κ β ℓ P p (take P 0 u) + penalty n (tau A P p) u := by
  rw [inside_take,stress,total,penalty]
  simp only [mul_sum,← sum_add_distrib,LinearMap.smul_apply,smul_eq_mul]
  refine sum_le_sum fun v hv => sum_le_sum fun i _ => ?_
  rw [tau_sq hA]
  let j := i+offset M v.1
  let x := diff u v.1 i
  let a := diff (masked P p) v.1 i
  let w := Vibration.wt n v
  have hw : 0 < w := wt_pos n v
  have hp := rad_pos v
  have hx : ‖x‖^2 ≤ 2*(‖u j‖^2+‖u i‖^2) := norm_sq_sub_le _ _
  change 1/2 * L v x a ≤ 1/2 * change m n χ κ β ℓ P p v i x +
    w * (4*A*(‖a‖^2+jump P i j)) * (‖u j‖^2+‖u i‖^2)
  by_cases h : P i ∧ P j
  · have e : a = diff p v.1 i := by
      change masked P p j - masked P p i = _
      rw [masked_in h.1,masked_in h.2]; rfl
    have b := sm v hv i h.1 h.2 (Or.inl h.1)
    rw [change,ite_eq_left h,jump,ite_eq_left (iff_of_true h.1 h.2),add_zero,e]
    have he := (abs_le.mp ((hr v _ (b.trans (by
      linarith only [mul_le_mul_of_nonneg_right hδ hp.le]))).2 x)).1
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg (diff p v.1 i)) (rad_one v)) 2)
      (show 0 ≤ A*w*‖x‖^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ A*w*‖diff p v.1 i‖^2 by positivity)
    unfold w at *
    linarith only [he,h₁,h₂,show 0 ≤ A*Vibration.wt n v*‖diff p v.1 i‖^2*‖x‖^2 by positivity]
  rw [change,ite_eq_right h,Pi.zero_apply,mul_zero,zero_add]
  by_cases eq : P i ↔ P j
  · have hi : ¬P i := by tauto
    have hj := mt eq.mpr hi
    have e : a = 0 := sub_eq_zero.mpr ((masked_out hj).trans (masked_out hi).symm)
    rw [e,map_zero,jump,ite_eq_left eq]; simp
  rw [jump,ite_eq_right eq]
  have hh : |L v x a| ≤ 3*(A*w*‖x‖^2)*‖a‖ := by
    apply linear_bound (v := v) (by positivity) hl
    intro d hd
    have h₁ := (hr v d hd).1.1 x
    have h₂ := (hr v d hd).2 x
    rw [abs_sub_comm] at h₂
    have tr (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_sub_le x y 0
    refine (tr _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
    unfold w; ring
  have h₁ := mul_le_mul_of_nonneg_left (show 2*‖a‖ ≤ ‖a‖^2+1 by nlinarith [sq_nonneg (‖a‖-1)])
    (show 0 ≤ A*w*‖x‖^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ A*w*(‖a‖^2+1) by positivity)
  linarith only [h₁,h₂,(le_abs_self _).trans hh,show 0 ≤ A*w*‖x‖^2*‖a‖ by positivity]

end LJ.Exp.Deformation
