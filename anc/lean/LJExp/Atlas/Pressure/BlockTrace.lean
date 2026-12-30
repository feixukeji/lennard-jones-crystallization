import LJExp.Atlas.Pressure.BlockMoments

/-! # Integrable local trace estimate on an unweighted dyadic tile -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t c a b δ C P σ : ℝ} {d j M : ℕ} [NeZero M] {z : Flag I}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ} {μ : Measure (Pair J (Tor M))}

def traceCost (δ c P C : ℝ) :=
  bill δ (P + blockCost c) (18*highCost C (10000*(P+blockCost c)))

lemma traceCost_pos (hδ : 0 < δ) (hc : 0 < c) (hp : 0 < P) (hC : 0 < C) :
    0 < traceCost δ c P C := by
  have := blockCost_pos hc
  exact bill_pos hδ (by positivity) (mul_pos (by norm_num) (highCost_pos hC (by positivity)))

set_option maxHeartbeats 1200000 in
theorem block_trace (s : Stars (Gap.far K y R) q y) (T : (J → Plane) →L[ℝ] (I → Plane))
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ) (ht : 0 < t)
    (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hf' : Continuous H) (hk' : ∀ x, 0 ≤ H x) (h' : Pinned.Moments (potential H t) b)
    (hc : 0 < c) (hc' : c ≤ 1)
    (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (gy : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)
    (hT : ∀ v, squares (T v) = squares v) (hl : ∀ v, Labels.Locked K (T v))
    (hd : d = 2^j) (hz : deep K y z.1 (100*(16*d:ℕ)+40)) (hM : 16*(16*d) ≤ M)
    (hm : 1 ≤ 2*√t*M)
    (hδ : 0 < δ) (h₁ : 4*δ ≤ 1) (h₂ : 4*δ ≤ σ) (hP : 0 < P) (hC : 0 < C)
    (hg : Mean μ (fun x => G (Gap.box (16*d)) (discrepancy s z T M x)) P)
    (hstep : ∀ A : ℕ, A+1+2*d ≤ 32*d →
      ∃ Y, Mean μ Y (C*((32*d:ℕ):ℝ)^2/(t*((d:ℝ)^2*(d:ℝ)^σ)^2)) ∧
        ∀ x, stage A t (discrepancy s z T M x) ≤ Y x +
          C/(d:ℝ)^2 * sq (Gap.box (A+1+2*d)) (discrepancy s z T M x))
    (hi : Integrable (fun x => product (tile 0 d)
      (discrepancy s z T M x) (together s z T M x)) μ) :
    (∫ x, product (tile 0 d) (discrepancy s z T M x) (together s z T M x) ∂μ) ≤
      (d:ℝ)^2 * (traceCost δ c P C * profile δ (t*(d:ℝ)^2)) := by
  let W := discrepancy s z T M
  let S := Gap.box (16*d)
  have hd' : 1 ≤ d := by rw [hd]; exact Nat.one_le_pow _ _ (by decide)
  have hD : 1 ≤ 16*d := by omega
  have hW := discrepancy_meas s z T M
  have hit : tile 0 d ⊆ S := (tile_in d).trans (mono_box (by omega))
  have hbc := blockCost_pos hc
  have hav := average_pm s T hs hq hR hp ht hf hk h hf' hk' h' hc hc' gx gy hT hl hz hM hm
    (card_pos.mp (by rw [tile_card]; positivity)) hit
  rw [tile_card,Nat.cast_pow] at hav
  let D := 10000*(P+blockCost c)
  have hD' : 0 < D := by unfold D; positivity
  have hhc := highCost_pos hC hD'
  refine tile_product hd ht hδ h₁ (add_pos hP hbc) (mul_pos (by norm_num : (0:ℝ) < 18) hhc)
    hi ?_ ?_ (hav.1.mono ?_) (hav.2.mono ?_) ?_
  · intro o l h₀ ho k
    refine (projection_pm s T hs hq hR hp ht hf hk h hf' hk' h' hc hc' gx gy hT hz hM
      hD hδ (by linarith) o l h₀ (ho.trans hit) k).mono ?_
    gcongr; exact le_add_of_nonneg_left hP.le
  · exact (mean_le hg (G_meas hW _).aestronglyMeasurable (fun _ => G_nn _ _)
      (fun x => G_mono hit _)).mono (le_add_of_nonneg_right hbc.le)
  · gcongr; exact le_add_of_nonneg_left hP.le
  · gcongr; exact le_add_of_nonneg_left hP.le
  intro Q hQ
  have hS : S.Nonempty := card_pos.mp (by unfold S; rw [box_card]; positivity)
  have ha := (average_pm s T hs hq hR hp ht hf hk h hf' hk' h' hc hc' gx gy hT hl hz hM hm
    hS (Subset.refl _)).1
  have he : 1 ≤ √(t*S.card) := by
    have hlt : (d:ℝ)^2 ≤ S.card := by
      unfold S; rw [box_card,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show d ≤ 2*(16*d)+1 by omega)) 2
    exact Real.one_le_sqrt.mpr (hQ.trans (mul_le_mul_of_nonneg_left hlt ht.le))
  have h₀ := initial_mass hd' hW hg (ha.mono (div_le_self hbc.le he)) hP hbc
  have hh := high_stage hd' ht hQ (by linarith : 0 < σ) hC hD' hW h₀ hstep
  obtain ⟨h₃,h₄⟩ := high_decay hd' ht hQ hδ h₁ h₂ hhc hW hh
  exact ⟨h₃,h₄.mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hhc.le) (sq_nonneg _))⟩

end LJ.Exp.Atlas.Pressure
