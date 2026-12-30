import LJExp.Deformation.Extension

/-! # Summable control of all physical pairs, including long pairs

This part of the form estimate uses the physical distances only. In
particular the graph of good stars may have nontrivial holonomy.
-/

open Finset Function Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Low Vibration

variable {I : Type} [Fintype I] [Nonempty I] {y u : I → Plane} {K : I → Prop}
  {M : ℕ} [NeZero M] {n : ℝ}

def length (y : I → Plane) (i j : I) := ‖y j-y i‖ / aLJ

def weight (n d : ℝ) := d^(-n)/d^2

def physicalForm (n : ℝ) (y u : I → Plane) :=
  ∑ i, ∑ j ∈ univ.erase i, weight n (length y i j) * ‖u j-u i‖^2

lemma spread_value (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hr : room y M)
    (u : I → Plane) (i : I) : spread M y u (offset M (approx y i)) = u i := by
  rw [spread_at hr (approx_mem y i),sample,nearest_approx hs]

theorem physical_point (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (h : Buffered K y) (hu : Labels.Locked K u) (hr : room y M) (i j : I) :
    ‖u i-u j‖^2 ≤ 32*overlap*Pinned.H M*shortSq y u := by
  have h₁ := Pinned.point_diff (spread M y u) (offset M (approx y i)) (offset M (approx y j))
  rw [spread_value hs hr,spread_value hs hr] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left (spread_gradient hr h hu)
    (mul_nonneg (by norm_num) (zero_le_one.trans (Pinned.H_one M)))).trans_eq (by ring))

omit [Fintype I] [Nonempty I] in
lemma rounded_length (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (i j : I) (hij : j ≠ i) :
    ‖triPoint 1 (approx y j-approx y i)‖ ≤ 200 * length y i j := by
  have ha := aLJ_pos
  have e := norm_sub_le_norm_sub_add_norm_sub (pos (approx y j)) (y j) (pos (approx y i))
  have e' := norm_sub_le_norm_sub_add_norm_sub (y j) (y i) (pos (approx y i))
  rw [norm_sub_rev (pos (approx y j)) (y j)] at e
  have hi := approx_dist y i
  have hj := approx_dist y j
  rw [pos,pos,← Low.triPoint_sub',Local.triPoint_smul meshSize,norm_smul,
    Real.norm_of_nonneg mesh_pos.le] at e
  unfold pos at e' hi hj
  unfold meshSize at hi hj e e'
  rw [length,← mul_div_assoc,le_div_iff₀ ha]
  linarith only [e,e',hi,hj,hs j i hij,ha]

lemma weight_le (hn : 2 < n) {r d : ℝ} (hr : 0 < r) (he : r ≤ 200*d) :
    weight n d ≤ (200^n * 200^2) * weight n r := by
  have hd : 0 < d := by linarith
  have h₁ : d^(-n) ≤ 200^n * r^(-n) := by
    have h₂ : r/200 ≤ d := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (by linarith : -n ≤ 0)).trans_eq ?_
    rw [Real.div_rpow hr.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 200),
      div_inv_eq_mul,mul_comm]
  have h₂ : 1 / d^2 ≤ 200^2 * (1/r^2) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
    exact pow_le_pow_left₀ hr.le he _
  exact le_trans (le_of_eq (by unfold weight; ring))
    ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by unfold weight; ring))

private lemma row (hn : 2 < n) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hr : room y M) (u : I → Plane) (i : I) :
    ∑ j ∈ univ.erase i, weight n (length y i j) * ‖u j-u i‖^2 ≤
      (200^n * 200^2) * ∑ v ∈ cut M, Vibration.wt n v *
        ‖diff (spread M y u) v.1 (offset M (approx y i))‖^2 := by
  let S := univ.erase i
  have hj (j) (h : j ∈ S) := (mem_erase.mp h).1
  let d := fun j => if h : j ∈ S then
    (⟨approx y j-approx y i,sub_ne_zero.mpr ((approx_injective hs).ne (hj j h))⟩ : NZ)
    else ⟨(1,0),by simp⟩
  have de (j) (h : j ∈ S) : (d j).1 = approx y j-approx y i := by simp [d,h]
  rw [mul_sum]
  refine sum_le_sum_of_injOn d ?_ ?_ ?_ ?_
  · intro j h k g e
    exact approx_injective hs (sub_left_inj.mp
      ((de j h).symm.trans ((congrArg Subtype.val e).trans (de k g))))
  · intro _ he
    obtain ⟨j,h,rfl⟩ := mem_image.mp he
    rw [mem_cut,Vibration.rad,de _ h]
    exact hr.dist (approx_mem _ _) (approx_mem _ _)
  · intro j hj'
    have he : offset M (approx y i) + offset M (d j).1 = offset M (approx y j) := by
      rw [de j hj']; ext <;> simp [offset]
    rw [diff,he,spread_value hs hr,spread_value hs hr,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_le hn (rad_pos (d j))
      (by rw [Vibration.rad,de _ hj']; exact rounded_length hs _ _ (hj j hj'))) (sq_nonneg _)
  · intro v _ _
    have := wt_pos n v
    positivity

omit [Nonempty I] in
lemma exists_room (y : I → Plane) : ∃ M : ℕ, 0 < M ∧ room y M := by
  let D := 2*‖y‖ + 2*aLJ
  obtain ⟨M,hM⟩ := exists_nat_gt (4*D/meshSize)
  have hD : 0 < D := by have := aLJ_pos; unfold D; positivity
  exact ⟨M,by exact_mod_cast (div_pos (by positivity : 0 < 4*D) mesh_pos).trans hM,
    fun i j => by
      have h₁ := (div_lt_iff₀ mesh_pos).mp hM
      unfold D at h₁
      linarith only [norm_sub_le (y i) (y j),norm_le_pi_norm y i,norm_le_pi_norm y j,h₁]⟩

def formCost (n : ℝ) := 200^n * 200^2 * weightSum n * (2*overlap)

lemma formCost_nn (n : ℝ) : 0 ≤ formCost n := by
  have := weightSum_nonneg n
  have := overlap_nonneg
  unfold formCost; positivity

omit [Nonempty I] in
theorem physical_bound (hn : 2 < n) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (h : Buffered K y) (hu : Labels.Locked K u) :
    physicalForm n y u ≤ formCost n * shortSq y u := by
  cases isEmpty_or_nonempty I with
  | inl hi => simp [physicalForm,shortSq]
  | inr hi =>
    obtain ⟨M,hM,hr⟩ := exists_room y
    let _ : NeZero M := ⟨hM.ne'⟩
    let F (a : Tor M) := ∑ v ∈ cut M, Vibration.wt n v * ‖diff (spread M y u) v.1 a‖^2
    let j := offset M ∘ approx y
    have inj : Injective j := fun i k e => approx_injective hs
      (hr.inj (approx_mem _ _) (approx_mem _ _) e)
    have hh : ∑ i, F (j i) ≤ ∑ a, F a := by
      rw [← sum_image inj.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg fun _ _ => mul_nonneg (wt_pos _ _).le (sq_nonneg _))
    have ht : ∑ a, F a ≤ weightSum n * (2*overlap*shortSq y u) := by
      unfold F
      rw [sum_comm]
      exact (weighted_le hn _ _).trans (mul_le_mul_of_nonneg_left (spread_gradient hr h hu)
        (weightSum_nonneg n))
    refine (sum_le_sum (s := univ) fun i _ => row hn hs hr u i).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hh.trans ht) (by positivity : (0:ℝ) ≤ 200^n * 200^2)).trans_eq
      (by unfold formCost; ring)

omit [Nonempty I] in
theorem physical_tail (hn : 2 < n) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Type} [Fintype I] {y u : I → Plane} {K : I → Prop},
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → Buffered K y → Labels.Locked K u →
      ∑ i, ∑ j ∈ univ.erase i, (if R ≤ length y i j then
        weight n (length y i j)*‖u j-u i‖^2 else 0) ≤ ε * shortSq y u := by
  let p := (2+n)/2
  have hp : 2 < p := by unfold p; linarith
  have hpn : 0 < n-p := by unfold p; linarith
  have ht : Tendsto (fun r : ℝ => r^(-(n-p))*formCost p) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hpn).mul_const (formCost p)
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds he))).exists
  have hR0 := zero_lt_one.trans_le hR
  refine ⟨R,hR,fun {I} _ {y u K} hs h hu => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hR' (shortSq_nn y u))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (physical_bound hp hs h hu) (by positivity))
  simp only [physicalForm,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · rename_i h'
    have hl := hR0.trans_le h'
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [weight,weight,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [show -n = -(n-p)+ -p by ring,Real.rpow_add hl]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR0 h' (by linarith))
      (by positivity)
  · have := aLJ_pos
    unfold weight length; positivity

end LJ.Exp.Deformation
