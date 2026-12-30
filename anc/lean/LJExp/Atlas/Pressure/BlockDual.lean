import LJExp.Atlas.Pressure.Sobolev

/-! # Low-mass bounds for block averages and single sites -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {y u : I → Plane} {K : I → Prop} {q R : ℝ}
  {M L : ℕ} [NeZero M] {t : ℝ} {S : Finset Site}

lemma spread_squares [Nonempty I] (hm : room y M) :
    squares (spread M y u) ≤ overlap * squares u := by
  let a := fun i => ‖u i‖^2
  have h : ∑ d ∈ cells y, a (nearest y (pos d)) ≤ overlap*squares u := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun d => nearest y (pos d))
      (fun _ _ => mem_univ _),squares,mul_sum]
    refine sum_le_sum fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_right (fiber_size y i)
      (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hd => le_of_eq (congrArg a (mem_filter.mp hd).2)
  let p := fun d : ↥(cells y) => offset M d.1
  have hp : Function.Injective p := fun i j e => Subtype.ext (hm.inj i.2 j.2 e)
  refine le_trans (le_of_eq ?_) h
  rw [← sum_attach]
  symm
  refine Fintype.sum_of_injective p hp _ _ ?_ ?_
  · intro i hi
    have hz : spread M y u i = 0 := by
      by_contra hh
      obtain ⟨d,hd,h',_⟩ := spread_support hh
      exact hi ⟨⟨d,hd⟩,h'⟩
    simp [hz]
  intro d
  unfold p
  rw [spread_at hm d.2]; rfl

lemma graph_fourth (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hR : 0 ≤ R) (hu : Labels.Locked K u)
    (ht : 0 < t) :
    (∑ i, (√t * ‖u i‖^2)^2) ≤
      (4*overlap*(Intrinsic.gradient s u + t*squares u))^2 := by
  cases isEmpty_or_nonempty I with
  | inl h => simp; positivity
  | inr h =>
    obtain ⟨A,hA,hroom⟩ := exists_room y
    obtain ⟨B,hB⟩ := exists_nat_gt (1/(2*√t))
    let M := A+B
    let _ : NeZero M := ⟨by unfold M; omega⟩
    have hm : room y M := fun i j => (hroom i j).trans
      (mul_le_mul_of_nonneg_left (by unfold M; push_cast; linarith [Nat.cast_nonneg (α := ℝ) B])
        mesh_pos.le)
    have hp : 1 ≤ 2*√t*M := by
      have h₁ := (div_lt_iff₀ (by positivity)).mp hB
      unfold M
      push_cast
      nlinarith [mul_nonneg (Real.sqrt_nonneg t) (Nat.cast_nonneg (α := ℝ) A)]
    let v := spread M y (modulus u)
    have hi : Function.Injective (fun i => offset M (approx y i)) :=
      fun i j e => approx_injective hs (hm.inj (approx_mem y i) (approx_mem y j) e)
    have h₁ := tor_fourth (Real.sqrt_pos.mpr ht) hp v
    rw [Real.sq_sqrt ht.le] at h₁
    refine le_trans ?_ (h₁.trans (pow_le_pow_left₀
      (add_nonneg (gradSq_nonneg _) (mul_nonneg (by positivity) (squares_nn _))) ?_ 2))
    · refine sum_le_sum_of_injOn _ hi.injOn (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
      intro i _
      unfold v
      rw [spread_value hs hm,norm_modulus]
    have h₂ := (spread_gradient hm (buffer hR s) (modulus_locked hu)).trans
      (mul_le_mul_of_nonneg_left (modulus_short s hR hu)
        (mul_nonneg (by norm_num) overlap_nonneg))
    have h₃ : squares v ≤ overlap * squares u := by
      have h := spread_squares (u := modulus u) hm
      simpa only [squares,norm_modulus] using! h
    change gradSq v ≤ _ at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ ht.le,
      mul_nonneg overlap_nonneg (Intrinsic.gradient_nn s u)]

lemma tor_average (ht : 0 < t) (hm : 1 ≤ 2*√t*M) (v : Tor M → Plane)
    (hs : S.Nonempty) (hi : Set.InjOn (offset M) S) :
    √t * Real.sqrt S.card * ‖av S (periodic M v)‖^2 ≤ 4*(gradSq v+t*squares v) := by
  have h := avg_fourth S hs (periodic M v) v (offset M) hi (fun _ _ => rfl)
    (Real.sqrt_pos.mpr ht) (add_nonneg (gradSq_nonneg _) (mul_nonneg (by positivity)
      (squares_nn _))) (tor_fourth (Real.sqrt_pos.mpr ht) hm v)
  rw [Real.sq_sqrt ht.le] at h
  exact h.trans (by linarith only [gradSq_nonneg v])

lemma graph_average (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hR : 0 ≤ R) (hu : Labels.Locked K u)
    (ht : 0 < t) (z : Flag I) (hS : S.Nonempty)
    (hi : Set.InjOn (fun a => (Gap.move s a z).1) S) :
    √t * Real.sqrt S.card * ‖av S (field s z u)‖^2 ≤
      4*overlap*(Intrinsic.gradient s u+t*squares u) :=
  avg_fourth S hS _ u _ hi (fun _ _ => norm_read _ _) (Real.sqrt_pos.mpr ht)
    (mul_nonneg (mul_nonneg (by norm_num) overlap_nonneg)
      (add_nonneg (Intrinsic.gradient_nn _ _) (mul_nonneg ht.le (squares_nn _))))
    (graph_fourth s hs hR hu ht)

end LJ.Exp.Atlas.Pressure
