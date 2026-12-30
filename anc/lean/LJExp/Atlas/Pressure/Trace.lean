import LJExp.Atlas.Pressure.Integrate

/-! # From a family of local couplings to a comparison of the two traces -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t a b m n κ β ℓ B C D c P σ δ : ℝ} {M N₀ d : ℕ} [NeZero M] {χ : ℝ → ℝ}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ}

def charge (A C δ : ℝ) (j : ℕ) (t : ℝ) :=
  A*profile (1/2) t + C*(((2:ℝ)^j)^2 * profile δ (t*((2:ℝ)^j)^2))

lemma charge_nn (ha : 0 < a) (hc : 0 < C) (ht : 0 < t) (δ : ℝ) (j : ℕ) :
    0 ≤ charge a C δ j t := by
  have := profile_pos (1/2) ht
  have := profile_pos δ (by positivity : 0 < t*((2:ℝ)^j)^2)
  unfold charge; positivity

lemma mass_floor (ht : mass M/2 ≤ t) : 1 ≤ 2*√t*M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have ht' := (half_pos (mass_pos M)).trans_le ht
  unfold mass at ht
  field_simp at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt ht'.le]
  linarith

omit [Fintype I] in
lemma all_small (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hl : ∀ v, Labels.Locked K (T v))
    (hh : Pinned.Moments (potential H t) b)
    (hs : atSite H t 0 = Euclidean.trace H t/(M:ℝ)^2) (ha : 0 ≤ a)
    (h : ∀ i, siteError T F H t (e i) ≤ a) (z : Flag I) (d : ℕ) :
    localSum s (siteError T F H t) d z ≤ (d:ℝ)^2*a := by
  have h' (i) : siteError T F H t i ≤ a := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi; exact h j
    simp only [siteError,hl _ i ((he i).mpr hi),norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,integral_zero,zero_div,← hs]
    exact (sub_nonpos.mpr (site_nn hh 0)).trans ha
  refine (sum_le_sum (s := tile 0 d) fun i _ => h' (Gap.move s i z).1).trans_eq ?_
  rw [sum_const,tile_card,nsmul_eq_mul,Nat.cast_pow]

lemma trace_sum (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) (he : ∀ i, K i ↔ i ∉ Set.range e)
    (hT : ∀ x j, T x (e j) = x j) (h : Pinned.Moments (potential F t) a)
    (H : (Tor M → Plane) → ℝ) :
    total s (siteError T F H t) 1 =
      6*(Euclidean.trace F t - Fintype.card J/(M:ℝ)^2*Euclidean.trace H t) := by
  rw [total_one s e he]
  simp only [siteError_at T e hT,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,site_sum h]
  ring

def baseCost (N₀ : ℕ) (c B D : ℝ) := ((N₀:ℝ)+1)^2 * singleCost c B D

lemma baseCost_pos (N₀ : ℕ) (hc : 0 < c) (B D : ℝ) : 0 < baseCost N₀ c B D := by
  have := singleCost_pos hc B D
  unfold baseCost; positivity

set_option maxHeartbeats 1600000 in
theorem trace_compare (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (hl : ∀ v, Labels.Locked K (T v))
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hy : ∀ i j, ‖y i-y j‖ ≤ M*aLJ) (hpin : ∃ i, K i)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hℓ : 0 < ℓ)
    (hB : 0 < B) (hD : 0 < D) (hloss : loss n (cut M) ≤ D)
    (hw : ∀ v, ∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖)
    (ht : mass M/2 ≤ t) (hc : 0 < c) (hc' : c ≤ 1)
    (hF : F = model m n χ κ β ℓ M s T) (hH : H = Kper m n χ κ β ℓ M)
    (nf : ∀ x, 0 ≤ F x) (nh : ∀ x, 0 ≤ H x)
    (sf : SmoothEnergy (Euclidean.lift (potential F t)))
    (sh : SmoothEnergy (Euclidean.lift (potential H t)))
    (h : Pinned.Moments (potential F t) (32*Real.exp 1^2*(2/t)))
    (h' : Pinned.Moments (potential H t) b)
    (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (gy : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)
    (heq : potential H t = massive H t)
    (hδ : 0 < δ) (h₁ : 4*δ ≤ 1) (h₂ : 4*δ ≤ σ) (hP : 0 < P) (hC : 0 < C)
    (hcouple : ∀ (z : Flag I) (L : ℕ), 1 ≤ L → 16*(3*L) ≤ M → deep K y z.1 (100*(3*L:ℕ)+40) →
      let W := discrepancy s z T M
      ∃ μ, Coupled (prob (potential F t)) (prob (potential H t)) μ ∧ IsProbabilityMeasure μ ∧
        Mean μ (fun x => G (Gap.box (L/2)) (W x)) P ∧
        ∀ A N : ℕ, 1 ≤ N → N₀ ≤ N → A+1+2*N ≤ L →
          ∃ Y, Mean μ Y (C*(L:ℝ)^2/(t*((N:ℝ)^2*(N:ℝ)^σ)^2)) ∧
          ∀ x, G (Gap.box A) (W x) + t*sq (Gap.box A) (W x) ≤
            Y x + C/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) (W x)) :
    6*(Euclidean.trace F t - Fintype.card J/(M:ℝ)^2*Euclidean.trace H t) ≤
    coverCost*(pins K).card * ∑ j ∈ range (depthCount M),
      charge (baseCost N₀ c B D) (traceCost δ c P C) δ j t := by
  have ht' := (half_pos (mass_pos M)).trans_le ht
  have hsite : ∀ i, atSite H t i = Euclidean.trace H t/(M:ℝ)^2 := by
    subst H; exact tor_site h' heq
  have hsing := single_trace s e T he hT hl hs hq hR hχ hk hk' hb hℓ hB hD hloss hw ht'
    hc hc' hF hH nf nh sf sh h h' gx gy (hsite 0)
  have hp := singleCost_pos hc B D
  have hp' := profile_pos (1/2) ht'
  have hA := baseCost_pos N₀ hc B D
  have hU := traceCost_pos hδ hc hP hC
  rw [← trace_sum s e T he hT h]
  obtain ⟨hn,hm,_⟩ := count_depth M
  refine transfer_all s hs hq hR hy hpin _ _ (charge_nn hA hU ht' δ) ?_ hn hm
  intro j z hz
  let d := (2:ℕ)^j
  have hd : 1 ≤ d := Nat.one_le_pow _ _ (by decide)
  have hd' : (2:ℝ)^j = d := by unfold d; push_cast; rfl
  have hv := profile_pos δ (by positivity : 0 < t*(d:ℝ)^2)
  rw [charge,hd']
  by_cases hc₀ : d ≤ N₀+1
  · refine (all_small s e T he hl h' (hsite 0) (by positivity) hsing z d).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    unfold baseCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc₀) 2) hp.le) hp'.le
  have hdep : deep K y z.1 (10000*d) := (active_iff.mp hz).2.resolve_left
    (show d ≠ 1 by omega)
  have hsize := deep_size hy hpin hdep
  have hdℝ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨μ,hμ,_,hg,hstep⟩ := hcouple z (32*d) (by omega) (by omega)
    (hdep.mono (by push_cast; linarith))
  rw [show 32*d/2 = 16*d by omega] at hg
  obtain ⟨hi,hi'⟩ := tile_eq s T e he hT hl hμ h h' hsite z (tile 0 d)
  have hcf : Continuous F := hF.symm ▸ (model_smooth m n hχ hk hk' hb hℓ M s T).continuous
  have hch : Continuous H := hH.symm ▸ (torus_contDiff m n hχ hk hk' hb hℓ M).continuous
  have hlocal := block_trace s T hs hq hR hμ ht' hcf nf h hch nh h' hc hc' gx gy
    (square_extend e he hT hl) hl (rfl : d = 2^j)
    (hdep.mono (by push_cast; linarith)) (by omega) (mass_floor ht) hδ h₁ h₂ hP hC hg
    (fun A hA => hstep A d hd (by omega) hA) hi
  rw [hi'] at hlocal
  exact hlocal.trans (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring)))

end LJ.Exp.Atlas.Pressure
