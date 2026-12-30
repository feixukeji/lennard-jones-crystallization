import LJExp.Atlas.Pressure.Scales

/-! # Marginal estimates valid for every coupling in a common chart -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t c a b : ℝ} {L M : ℕ} [NeZero M] {z : Flag I}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ} {μ : Measure (Pair J (Tor M))}

omit [Fintype I] in
lemma both_eq (s : Stars (Gap.far K y R) q y) (z : Flag I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) :
    both (readMap s z T) (periodicMap M) = discrepancy s z T M := by
  funext x i; rw [both,readMap_eq]; rfl

omit [Fintype I] in
lemma discrepancy_meas (s : Stars (Gap.far K y R) q y) (z : Flag I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) (M : ℕ) [NeZero M] (i : Site) :
    Measurable (fun x => discrepancy s z T M x i) := by
  rw [← both_eq]
  exact both_meas _ _ _

variable (s : Stars (Gap.far K y R) q y) (T : (J → Plane) →L[ℝ] (I → Plane))
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
  (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ) (ht : 0 < t)
  (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
  (hf' : Continuous H) (hk' : ∀ x, 0 ≤ H x) (h' : Pinned.Moments (potential H t) b)
  (hc : 0 < c)
  (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
  (gy : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)

include hs hq hR hp ht hf hk h hf' hk' h' hc gx gy

theorem marginal_steps (hl : ∀ x, Labels.Locked K (T x)) :
    let C := obsConst c * dualConst
    (∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖Intrinsic.step s (T (left x)) j v.1‖^2)
      (C*scale v)) ∧
    (∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖diff (right x) v.1 j‖^2) (C*scale v)) := by
  intro C
  constructor
  · intro v _ j
    have hx (u) : (increment s j v.1).comp T u = Intrinsic.step s (T u) j v.1 :=
      increment_apply s j v.1 (T u)
    simp only [← hx]
    unfold C
    rw [mul_assoc]
    exact gradient_observation (Couple.fst_mp hp) ht hf hk h hc gx _
      (mul_pos dualConst_pos (scale_pos v)) (fun u => by
        rw [hx]; exact inc_dual s hR hs hq (hl u) j v)
  intro v hv j
  unfold C
  rw [mul_assoc]
  exact gradient_observation (Couple.snd_mp hp) ht hf' hk' h' hc gy (torInc M j v.1)
    (mul_pos dualConst_pos (scale_pos v)) (fun u => tor_dual u j hv)

theorem marginal_square (hz : deep K y z.1 (100*L+40)) (hL : 1 ≤ L) (hM : 16*L ≤ M) :
    let W := discrepancy s z T M
    let C := 144*obsConst (c/12)
    Mean μ (fun x => G (Gap.box L) (W x)) (C*(L:ℝ)^4) ∧
    ∀ o d, 1 ≤ d → tile o d ⊆ Gap.box L →
      Mean μ (fun x => ‖av (tile o d) (W x)-av (Gap.box L) (W x)‖^2)
        (C*(L:ℝ)^2/(d:ℝ)^2) := by
  rw [← both_eq]
  refine local_moments hp ht hf hk h hf' hk' h' (by positivity) ?_ ?_ hL
  · intro x v
    simp only [readMap_eq]
    exact (mul_le_mul_of_nonneg_left (field_gradient s hs hq hR hz hL (T v))
      (show 0 ≤ c/12 by positivity)).trans ((by ring : c/12 * (12 * Intrinsic.gradient s (T v)) =
        c * Intrinsic.gradient s (T v)).trans_le (gx x v))
  intro x v
  exact (mul_le_mul (by linarith : c/12 ≤ c) (periodic_gradient hM v)
    (G_nn _ _) hc.le).trans (gy x v)

end LJ.Exp.Atlas.Pressure
