import LJExp.Atlas.Pressure.Projections

/-! # The mean and the dyadic projections of the sum of both fields -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → Plane}
  {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t c a b δ C : ℝ} {L M : ℕ} [NeZero M] {z : Flag I}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ} {μ : Measure (Pair J (Tor M))}

lemma mean_pm (hf : Mean ν (fun x => ‖f x‖^2) a) (hg : Mean ν (fun x => ‖g x‖^2) b)
    (hm : Measurable f) (hn : Measurable g) (h : 2*(a+b) ≤ C) :
    Mean ν (fun x => ‖f x-g x‖^2) C ∧ Mean ν (fun x => ‖f x+g x‖^2) C :=
  ⟨(mean_diff hf hg hm hn).mono h,(mean_le ((hf.add hg).mul (by norm_num : (0:ℝ) ≤ 2))
    (by fun_prop) (fun _ => sq_nonneg _) (fun _ => norm_sq_sum_le _ _)).mono h⟩

def together (s : Stars (Gap.far K y R) q y) (z : Flag I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) (M : ℕ) [NeZero M] (x : Pair J (Tor M)) :=
  field s z (T (left x)) + periodic M (right x)

def blockCost (c : ℝ) := (1000+8*overlap)*obsConst c

lemma blockCost_pos (hc : 0 < c) : 0 < blockCost c := by
  have := obsConst_pos hc
  have := overlap_nonneg
  unfold blockCost; positivity

lemma av_add (S : Finset Site) (X Y : Site → Plane) : av S (X+Y) = av S X + av S Y := by
  simp only [av,Pi.add_apply,sum_add_distrib,smul_add]

lemma tile_in (d : ℕ) : tile 0 d ⊆ Gap.box d := by
  simpa using tile_box (d := d) (o := 0) (U := 0) (by simp [Gap.mem_box])

variable (s : Stars (Gap.far K y R) q y) (T : (J → Plane) →L[ℝ] (I → Plane))
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
  (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ) (ht : 0 < t)
  (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
  (hf' : Continuous H) (hk' : ∀ x, 0 ≤ H x) (h' : Pinned.Moments (potential H t) b)
  (hc : 0 < c) (hc' : c ≤ 1)
  (gx : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
  (gy : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)
  (hT : ∀ v, squares (T v) = squares v)

include hs hq hR hp ht hf hk h hf' hk' h' hc hc' gx gy hT

theorem average_pm (hl : ∀ v, Labels.Locked K (T v))
    (hz : deep K y z.1 (100*L+40)) (hM : 16*L ≤ M) (hm : 1 ≤ 2*√t*M)
    {S : Finset Site} (hS : S.Nonempty) (hi : S ⊆ Gap.box L) :
    let D := blockCost c/√(t*S.card)
    Mean μ (fun x => ‖av S (discrepancy s z T M x)‖^2) D ∧
    Mean μ (fun x => ‖av S (together s z T M x)‖^2) D := by
  let X := readMap s z T
  let Y := periodicMap M
  have hi₁ : Set.InjOn (fun i => (Gap.move s i z).1) S := by
    intro i hj j hk h
    have e : (⟨i,hi hj⟩ : Square L) = ⟨j,hi hk⟩ := injective s hs hq hR hz h
    exact congrArg Subtype.val e
  have hi₂ : Set.InjOn (offset M) S := by
    intro i hj j hk h
    have e : (⟨i,hi hj⟩ : Square L) = ⟨j,hi hk⟩ := offset_inj hM h
    exact congrArg Subtype.val e
  have h₀ := card_pos.mpr hS
  have ha := overlap_nonneg
  let D := √(t*S.card)
  have hd : 0 < D := by unfold D; positivity
  have h₁ := mass_observe (Couple.fst_mp hp) ht hf hk h hc hc' gx (avMap S X)
    (by positivity : 0 < (4*overlap+1)/D) (fun v => by
      simp only [avMap_apply,X,readMap_eq]
      rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
      have h₁' := graph_average s hs hR (hl v) ht z hS hi₁
      rw [hT,← Real.sqrt_mul ht.le] at h₁'
      exact h₁'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (add_nonneg (Intrinsic.gradient_nn _ _) (mul_nonneg ht.le (squares_nn _)))))
  have h₂ := mass_observe (Couple.snd_mp hp) ht hf' hk' h' hc hc' gy (avMap S Y)
    (by positivity : 0 < 4/D) (fun v => by
      rw [avMap_apply,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
      have h₂' := tor_average ht hm v hS hi₂
      rw [← Real.sqrt_mul ht.le] at h₂'
      exact h₂')
  have he := mean_pm h₁ h₂ (by unfold sample; fun_prop) (by unfold sample; fun_prop)
    (show _ ≤ blockCost c/D by
      have := obsConst_pos hc
      unfold blockCost
      field_simp
      linarith)
  simp only [avMap_apply,X,readMap_eq] at he
  simp only [discrepancy,together,av_sub,av_add]
  exact he

set_option maxHeartbeats 600000 in
theorem projection_pm (hz : deep K y z.1 (100*L+40)) (hM : 16*L ≤ M)
    (hL : 1 ≤ L) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (o : Site) (d : ℕ) (hd : 0 < d) (ho : tile o (2*d) ⊆ Gap.box L) (k : Corners) :
    Mean μ (fun x => ‖av (tile (corner o d k) d) (together s z T M x) -
      av (tile o (2*d)) (together s z T M x)‖^2)
        (blockCost c*t^δ/t*((d:ℝ)^δ)^2/(d:ℝ)^2) := by
  let X := readMap s z T
  let Y := periodicMap M
  have hx (v) : sq (Gap.box L) (fun i => X i v) ≤ squares v := by
    have hi : Set.InjOn (fun i => (Gap.move s i z).1) (Gap.box L) := by
      intro i hj j hk h
      have e : (⟨i,hj⟩ : Square L) = ⟨j,hk⟩ := injective s hs hq hR hz h
      exact congrArg Subtype.val e
    rw [← hT]
    refine sum_le_sum_of_injOn _ hi (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
    intro i _
    simp only [X,readMap_eq,field,norm_read,le_refl]
  have hy (v) : sq (Gap.box L) (fun i => Y i v) ≤ squares v := by
    have hi : Set.InjOn (offset M) (Gap.box L) := by
      intro i hj j hk h
      have e : (⟨i,hj⟩ : Square L) = ⟨j,hk⟩ := offset_inj hM h
      exact congrArg Subtype.val e
    exact sum_le_sum_of_injOn _ hi (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have h₁ := project_mean (Couple.fst_mp hp) ht hf hk h hc hc' gx
    (fun v => Intrinsic.gradient_nn s (T v)) (X := X)
    (fun v => by simp only [X,readMap_eq]; exact field_gradient s hs hq hR hz hL _) hx hd ho hδ hδ' k
  have h₂ := project_mean (Couple.snd_mp hp) ht hf' hk' h' hc hc' gy gradSq_nonneg (X := Y)
    (fun v => (periodic_gradient hM v).trans (le_mul_of_one_le_left
      (gradSq_nonneg _) (by norm_num))) hy hd ho hδ hδ' k
  have hm := mean_pm h₁ h₂ (by unfold av sample; fun_prop) (by unfold av sample; fun_prop)
    (show _ ≤ blockCost c*projection δ t d by
      have := obsConst_pos hc
      have := proj_pos ht hd δ
      have := overlap_nonneg
      unfold blockCost
      field_simp
      linarith)
  have he := hm.2
  simp only [X,readMap_eq] at he
  rw [show blockCost c*t^δ/t*((d:ℝ)^δ)^2/(d:ℝ)^2 = blockCost c*projection δ t d
    by unfold projection; ring]
  simp only [together,av_add,add_sub_add_comm]
  exact he

end LJ.Exp.Atlas.Pressure
