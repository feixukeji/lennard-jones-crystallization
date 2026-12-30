import LJExp.Atlas.Pressure.Interior

/-! # Averaging over all translations of a small tile -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {U L d : ℕ}

lemma tile_offset {o a : Site} : a ∈ tile o d ↔ a-o ∈ tile 0 d := by
  simp only [tile,axis,mem_product,mem_Ico,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
  omega

lemma tile_box {o : Site} (ho : o ∈ Gap.box U) : tile o d ⊆ Gap.box (U+d) := by
  intro a ha
  simp only [tile,axis,mem_product,mem_Ico,Gap.mem_box] at *
  omega

lemma sum_tile (o : Site) (d : ℕ) (f : Site → ℝ) :
    ∑ a ∈ tile o d, f a = ∑ a ∈ tile 0 d, f (o+a) := by
  have e : tile o d = (tile 0 d).image (o+·) := by
    ext a
    rw [tile_offset,mem_image]
    exact ⟨fun h => ⟨a-o,h,add_sub_cancel _ _⟩,by rintro ⟨b,h,rfl⟩; simpa⟩
  rw [e,sum_image (add_right_injective o).injOn]

lemma tile_cover (U d : ℕ) (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (d:ℝ)^2 * (∑ i ∈ Gap.box U, f i) ≤
      ∑ o ∈ Gap.box (U+d), ∑ i ∈ tile o d, f i := by
  rw [sum_congr (s₁ := Gap.box (U+d)) rfl (fun o _ => sum_tile o d f)]
  rw [sum_comm]
  have h (a) (ha : a ∈ tile 0 d) : ∑ i ∈ Gap.box U, f i ≤ ∑ o ∈ Gap.box (U+d), f (o+a) := by
    refine sum_le_sum_of_injOn (·-a) (fun _ _ _ _ h => sub_left_inj.mp h) ?_
      (fun i _ => by rw [sub_add_cancel]) (fun _ _ _ => hf _)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp only [tile,axis,mem_product,mem_Ico,Gap.mem_box,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_zero,Prod.snd_zero] at ha hj ⊢
    omega
  simpa only [sum_const,tile_card,nsmul_eq_mul,Nat.cast_pow] using sum_le_sum h

lemma tile_overlap (U d : ℕ) (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ o ∈ Gap.box U, ∑ i ∈ tile o d, f i) ≤
      (d:ℝ)^2 * ∑ i ∈ Gap.box (U+d), f i := by
  rw [sum_congr (s₁ := Gap.box U) rfl (fun o _ => sum_tile o d f)]
  rw [sum_comm]
  have h (a) (ha : a ∈ tile 0 d) : ∑ o ∈ Gap.box U, f (o+a) ≤ ∑ i ∈ Gap.box (U+d), f i := by
    refine sum_le_sum_of_injOn (·+a) (add_left_injective a).injOn ?_
      (fun _ _ => le_rfl) (fun _ _ _ => hf _)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact add_box hj (by
      simp only [tile,axis,mem_product,mem_Ico,Prod.fst_zero,Prod.snd_zero] at ha
      rw [Gap.mem_box]; omega)
  simpa only [sum_const,tile_card,nsmul_eq_mul,Nat.cast_pow] using sum_le_sum h

def fluct (U L : ℕ) (W : Site → Plane) :=
  sq (Gap.box U) (fun i => W i - av (Gap.box L) W)
def means (U L d : ℕ) (W : Site → Plane) :=
  ∑ o ∈ Gap.box (U+d), ‖av (tile o d) W - av (Gap.box L) W‖^2

lemma smooth_fluct (W : Site → Plane) (U L : ℕ) (hd : 1 ≤ d) :
    fluct U L W ≤ 8*(d:ℝ)^2*G (Gap.box (U+d+d)) W + 2*means U L d W := by
  let z := av (Gap.box L) W
  have h (o : Site) : (∑ i ∈ tile o d, ‖W i-z‖^2) ≤
      8*(d:ℝ)^2*G (tile o d) W + 2*(d:ℝ)^2*‖av (tile o d) W-z‖^2 := by
    have hi (i) : ‖W i-z‖^2 ≤ 2*(‖W i-av (tile o d) W‖^2+‖av (tile o d) W-z‖^2) := by
      simpa only [sub_add_sub_cancel] using norm_sq_sum_le (W i-av (tile o d) W)
        (av (tile o d) W-z)
    refine (sum_le_sum fun i _ => hi i).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,tile_card,nsmul_eq_mul,Nat.cast_pow]
    linarith only [tile_variance W o hd]
  have hh := (tile_cover U d (fun i => ‖W i-z‖^2) (fun _ => sq_nonneg _)).trans
    (sum_le_sum fun o _ => h o)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^2 by positivity)
  have hg : ∑ o ∈ Gap.box (U+d), G (tile o d) W ≤
      (d:ℝ)^2 * G (Gap.box (U+d+d)) W := tile_overlap (U+d) d _ (gRow_nn W)
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl).trans_eq
    (by unfold means z; ring))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ} {W : Ω → Site → Plane}

lemma mean_smooth (hL : 1 ≤ L) (hd : 1 ≤ d) (h : U+d+d ≤ L) (hC : 0 < C)
    (hv : ∀ o d, 1 ≤ d → tile o d ⊆ Gap.box L →
      Mean μ (fun x => ‖av (tile o d) (W x)-av (Gap.box L) (W x)‖^2)
        (C*(L:ℝ)^2/(d:ℝ)^2)) :
    Mean μ (fun x => means U L d (W x)) (9*C*(L:ℝ)^4/(d:ℝ)^2) := by
  refine (mean_sum (Gap.box (U+d)) fun i hi => hv i d hd
    ((tile_box hi).trans (mono_box h))).mono ?_
  rw [sum_const,box_card,nsmul_eq_mul,Nat.cast_pow]
  have he : ((2*(U+d)+1:ℕ):ℝ) ≤ 3*(L:ℝ) := by exact_mod_cast (by omega)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity)).trans_eq (by ring)

end LJ.Exp.Atlas.Pressure
