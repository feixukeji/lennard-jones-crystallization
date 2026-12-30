import LJExp.Atlas.Pressure.Single

/-! # An integrable bound for the site error at every free vertex -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t a b m n κ β ℓ B C D c : ℝ} {M : ℕ} [NeZero M] {χ : ℝ → ℝ}
  {μ : Measure (Pair J (Tor M))}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ}

lemma single_low (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) (hT : ∀ x j, T x (e j) = x j)
    (hl : ∀ v, Labels.Locked K (T v)) (he : ∀ v, squares (T v) = squares v)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hR : 0 ≤ R)
    (ht : 0 < t) (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hc : 0 < c) (hc' : c ≤ 1)
    (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (i : J) :
    atSite F t i ≤ obsConst c*(4*overlap+1)/√t := by
  have hp := MeasurePreserving.id (prob (potential F t))
  let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) i
  have := overlap_nonneg
  have hh := mass_observe hp ht hf hk h hc hc' gx E (by positivity : 0 < (4*overlap+1)/√t)
    (fun v => by
      have h₁ := (single_le_sum (f := fun j => (√t * ‖T v j‖^2)^2)
        (fun _ _ => sq_nonneg _) (mem_univ (e i))).trans (graph_fourth s hs hR (hl v) ht)
      rw [hT,he] at h₁
      have hg := add_nonneg (Intrinsic.gradient_nn s (T v)) (mul_nonneg ht.le (squares_nn v))
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact (le_of_sq_le_sq h₁ (by positivity)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hg))
  exact (site_eq h hp i).2.symm.trans_le (hh.le.trans_eq (by ring))

lemma single_high (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ)
    (ht : 0 < t) (h : Pinned.Moments (potential F t) (32*Real.exp 1^2*(2/t)))
    (h' : Pinned.Moments (potential H t) b) (i : J)
    (hw : Mean μ (fun x => ‖left x i-right x 0‖^2) (D/t^2)) :
    atSite F t i - atSite H t 0 ≤ (2*D+128*Real.exp 1^2)/(t*√t) := by
  have h₁ := site_eq h (Couple.fst_mp hp) i
  have h₂ := site_eq h' (Couple.snd_mp hp) 0
  change Integrable (fun x => ‖left x i‖^2) μ ∧ (∫ x, ‖left x i‖^2 ∂μ) = atSite F t i at h₁
  change Integrable (fun x => ‖right x 0‖^2) μ ∧ (∫ x, ‖right x 0‖^2 ∂μ) = atSite H t 0 at h₂
  have h₃ : Mean μ (fun x => ‖left x i‖^2) (32*Real.exp 1^2*(2/t)) :=
    ⟨h₁.1,h₁.2.trans_le ((div_le_iff₀ h.pos).mpr (h.site i).le)⟩
  have hh := ((hw.mul (Real.sqrt_nonneg t)).add
    (h₃.mul (inv_nonneg.mpr (Real.sqrt_nonneg t)))).mul (by norm_num : (0:ℝ) ≤ 2)
  rw [← h₁.2,← h₂.2,← integral_sub h₁.1 h₂.1]
  refine (integral_mono (h₁.1.sub' h₂.1) hh.int (fun x => ?_)).trans (hh.le.trans_eq ?_)
  · have he := young (left x i-right x 0) (left x i) (Real.sqrt_pos.mpr ht)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at he
    have hz := norm_sub_sq_real (left x i) (right x 0)
    linarith only [he,hz,sq_nonneg ‖left x i-right x 0‖]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

def singleCost (c B D : ℝ) := obsConst c*(4*overlap+1) +
  (2*(4*B^2*(obsConst c*dualConst)*D^2)+128*Real.exp 1^2)

lemma singleCost_pos (hc : 0 < c) (B D : ℝ) : 0 < singleCost c B D := by
  have := obsConst_pos hc
  have := overlap_nonneg
  have := dualConst_pos
  unfold singleCost
  positivity

set_option maxHeartbeats 800000 in
theorem single_trace (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (hl : ∀ v, Labels.Locked K (T v))
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hℓ : 0 < ℓ)
    (hB : 0 < B) (hD : 0 < D) (hloss : loss n (cut M) ≤ D)
    (hw : ∀ v, ∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖)
    (ht : 0 < t) (hc : 0 < c) (hc' : c ≤ 1)
    (hF : F = model m n χ κ β ℓ M s T) (hH : H = Kper m n χ κ β ℓ M)
    (nf : ∀ x, 0 ≤ F x) (nh : ∀ x, 0 ≤ H x)
    (sf : SmoothEnergy (Euclidean.lift (potential F t)))
    (sh : SmoothEnergy (Euclidean.lift (potential H t)))
    (h : Pinned.Moments (potential F t) (32*Real.exp 1^2*(2/t)))
    (h' : Pinned.Moments (potential H t) b)
    (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (gy : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)
    (hs' : atSite H t 0 = Euclidean.trace H t/(M:ℝ)^2) (i : J) :
    siteError T F H t (e i) ≤ singleCost c B D * profile (1/2) t := by
  subst F H
  rw [siteError_at _ e hT,← hs',profile]
  have hf := model_smooth m n hχ hk hk' hb hℓ M s T
  have hh := torus_contDiff m n hχ hk hk' hb hℓ M
  have ho := overlap_nonneg
  have h₀ := obsConst_pos hc
  have hd := dualConst_pos
  split
  · have h₁ := single_low s e T hT hl (square_extend e he hT hl) hs hR ht hf.continuous
      nf h hc hc' gx i
    rw [← mul_div_assoc,mul_one]
    exact ((sub_le_self _ (site_nn h' 0)).trans h₁).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  obtain ⟨μ,hμ,_,hscore⟩ := sync (single i) (single 0) ht hf hh nf nh sf sh h h'
  obtain ⟨hx,hy⟩ := marginal_steps s T hs hq hR hμ ht hf.continuous nf h hh.continuous nh h'
    hc gx gy hl
  have h₁ := single_diff i ht hD hloss hB (mul_pos h₀ hd) hscore fun r hr =>
    single_drive s e T he hT hl i hχ hk hk' hb hℓ hB hw hx hy hr
  rw [← Real.sqrt_eq_rpow,← mul_div_assoc,mul_one]
  exact (single_high hμ ht h h' i h₁).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end LJ.Exp.Atlas.Pressure
