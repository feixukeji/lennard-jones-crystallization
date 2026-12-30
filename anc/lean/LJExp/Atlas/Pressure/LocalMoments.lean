import LJExp.Atlas.Pressure.Observations

/-! # Bounds for changes of average and the terminal scale -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)

lemma av_sub (S : Finset Site) (X Y : Site → Plane) : av S (X-Y) = av S X - av S Y := by
  simp only [av,Pi.sub_apply,sum_sub_distrib,smul_sub]

variable {I J : Type} [Fintype I] [Fintype J] {t c a b : ℝ} {L : ℕ}
  {F : (I → Plane) → ℝ} {H : (J → Plane) → ℝ} {μ : Measure (Pair I J)}
  (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ) (ht : 0 < t)
  (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
  (hf' : Continuous H) (hk' : ∀ x, 0 ≤ H x) (h' : Pinned.Moments (potential H t) b)
  (hc : 0 < c) {X : Site → (I → Plane) →L[ℝ] Plane} {Y : Site → (J → Plane) →L[ℝ] Plane}
  (gx : ∀ x v, c*G (Gap.box L) (fun i => X i v) ≤ F (x+v)+F (x-v)-2*F x)
  (gy : ∀ x v, c*G (Gap.box L) (fun i => Y i v) ≤ H (x+v)+H (x-v)-2*H x)

include hp ht hf hk h hf' hk' h' hc gx gy

lemma change_average {d : ℕ} {o : Site} (hd : 1 ≤ d) (ho : tile o d ⊆ Gap.box L)
    {S : Finset Site} (hs : S.Nonempty) (hS : S ⊆ tile o d) :
    Mean μ (fun x => ‖av S (both X Y x)-av (tile o d) (both X Y x)‖^2)
      (4*obsConst c*(4*(d:ℝ)^2/S.card)) := by
  have := card_pos.mpr hs
  refine both_observation hp ht hf hk h hf' hk' h' hc gx gy
    (fun v => av S v-av (tile o d) v) (avMap S X-avMap (tile o d) X)
    (avMap S Y-avMap (tile o d) Y) (by simp only [sub_apply,avMap_apply,forall_const])
    (by simp only [sub_apply,avMap_apply,forall_const]) (fun x y => ?_) (by positivity) ?_
  · rw [av_sub,av_sub]; abel
  intro v
  exact (avg_diff_bound hd hs hS v).trans (mul_le_mul_of_nonneg_left (G_mono ho v) (by positivity))

theorem local_moments (hL : 1 ≤ L) :
    let C := 144*obsConst c
    Mean μ (fun x => G (Gap.box L) (both X Y x)) (C*(L:ℝ)^4) ∧
    ∀ o d, 1 ≤ d → tile o d ⊆ Gap.box L →
      Mean μ (fun x => ‖av (tile o d) (both X Y x)-av (Gap.box L) (both X Y x)‖^2)
        (C*(L:ℝ)^2/(d:ℝ)^2) := by
  intro C
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₂ : (2*(L:ℝ)+1)^2 ≤ 9*(L:ℝ)^2 := by nlinarith
  have hc' := obsConst_pos hc
  constructor
  · have hi (i : Site) (hi : i ∈ Gap.box L) (v : Site) (hv : v = (1,0) ∨ v = (0,1)) :
        Mean μ (fun x => ‖both X Y x (i+v)-both X Y x i‖^2) (4*obsConst c*1) := by
      refine both_observation hp ht hf hk h hf' hk' h' hc gx gy
        (fun W => W (i+v)-W i) (X (i+v)-X i) (Y (i+v)-Y i)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp only [Pi.sub_apply]; abel)
        one_pos (fun W => ?_)
      rw [one_mul]
      refine le_trans ?_ (single_le_sum (f := gRow W) (fun j _ => gRow_nn _ _) hi)
      rcases hv with rfl|rfl <;> simp [gRow]
    refine (mean_sum (Gap.box L) fun i ha =>
      (hi i ha _ (.inl rfl)).add (hi i ha _ (.inr rfl))).mono ?_
    rw [sum_const,box_card,nsmul_eq_mul]
    push_cast
    have h₃ : (L:ℝ)^2 ≤ (L:ℝ)^4 := pow_le_pow_right₀ h₁ (by decide)
    unfold C
    linarith only [mul_le_mul_of_nonneg_right h₂ hc'.le,
      mul_le_mul_of_nonneg_right h₃ hc'.le,mul_nonneg hc'.le (sq_nonneg (L:ℝ))]
  intro o d hd ho
  have hs : (tile o d).Nonempty := card_pos.mp (by rw [tile_card]; positivity)
  have hsub := ho
  rw [box_tile] at hsub ⊢
  refine (change_average hp ht hf hk h hf' hk' h' hc gx gy
    (by omega) (box_tile L).ge hs hsub).mono ?_
  rw [tile_card]
  push_cast
  unfold C
  field_simp
  linarith only [h₂]

end LJ.Exp.Atlas.Pressure
