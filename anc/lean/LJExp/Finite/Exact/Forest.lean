import LJExp.Finite.Exact.Closed
import LJExp.Deformation.Actual
import LJExp.Euclidean.Asymptote

/-!
# A uniform Gaussian bound on the retained integral

At every free vertex use one short edge going strictly upwards. The
resulting difference coordinates are triangular with unit Jacobian. The
bound has no factor growing with the diameter per particle.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Deformation
open Pinned (ee ee_mono retainedIndex)

variable {I : Type} [Fintype I]

private def subtract (A : I → (I → Plane) → Plane) (S : Finset I) (x : I → Plane) (i : I) :=
  if i ∈ S then x i-A i x else x i

omit [Fintype I] in
private lemma subtract_meas (A : I → (I → Plane) → Plane) (hA : ∀ i, Measurable (A i))
    (S : Finset I) : Measurable (subtract A S) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ S
  · simp only [subtract,hi,ite_true]; exact (measurable_pi_apply _).sub (hA _)
  simp only [subtract,hi,ite_false]; exact measurable_pi_apply _

private lemma shear {A : I → (I → Plane) → Plane} (i : I) (hm : ∀ j, Measurable (A j))
    (ha : ∀ x y, (∀ j, j ≠ i → x j = y j) → A i x = A i y)
    {W : (I → Plane) → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ x, W (subtract A {i} x)) = ∫⁻ x, W x := by
  let P := fun j : I => j ≠ i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Plane) P
  have he : MeasurePreserving e.symm := (volume_preserving_piEquivPiSubtypeProd
    (fun _ : I => Plane) P).symm _
  have h₁ := he.lintegral_comp_emb e.symm.measurableEmbedding W
  have h₂ := he.lintegral_comp_emb e.symm.measurableEmbedding (W ∘ subtract A {i})
  rw [← h₁]
  refine h₂.symm.trans ?_
  rw [Measure.volume_eq_prod,lintegral_prod (fun z => (W ∘ subtract A {i}) (e.symm z))
    ((hW.comp (subtract_meas A hm {i})).comp e.symm.measurable).aemeasurable,
    lintegral_prod (fun z => W (e.symm z)) (hW.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun u => ?_
  let b : {j // ¬ P j} → Plane := fun _ => A i (e.symm (u,0))
  have h₃ (v) : subtract A {i} (e.symm (u,v)) = e.symm (u,v-b) := by
    have hx (j) (hj : j ≠ i) : e.symm (u,v) j = e.symm (u,0) j := by
      simp [e,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,P,hj]
    have ha' := ha _ _ hx
    funext j
    by_cases hj : j = i
    · subst j
      rw [subtract,ite_eq_left (Finset.mem_singleton_self _),ha']
      simp only [e,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,P,ne_eq,not_true_eq_false,
        dite_false,Pi.sub_apply,b]
    simp [subtract,hj,e,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,P]
  simp only [Function.comp_apply,h₃]
  exact lintegral_sub_right_eq_self (fun v => W (e.symm (u,v))) b

private lemma triangular (rank : I → ℝ) (A : I → (I → Plane) → Plane)
    (hm : ∀ i, Measurable (A i))
    (ha : ∀ i x y, (∀ j, rank i < rank j → x j = y j) → A i x = A i y)
    (S : Finset I) {W : (I → Plane) → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ x, W (subtract A S x)) = ∫⁻ x, W x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have h (x : I → Plane) : subtract A ∅ x = x := by funext i; simp [subtract]
      simp_rw [h]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image rank hne
    have h (x) : subtract A S x = subtract A (S.erase i) (subtract A {i} x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [subtract,hi]
      by_cases hs : j ∈ S
      · have he : A j (subtract A {i} x) = A j x := by
          refine ha _ _ _ fun k hk => ?_
          have hn : k ≠ i := fun e => (hmin j hs).not_gt (e ▸ hk)
          simp [subtract,hn]
        simp only [subtract,Finset.mem_erase,hj,ne_eq,not_false_eq_true,hs,and_self,
          Finset.mem_singleton,ite_true,ite_false,he]
      simp [subtract,hj,hs]
    simp_rw [h]
    refine (shear i hm (fun x y hh => ha i x y fun j hj =>
      hh j (fun e => hj.ne (congrArg rank e.symm))) (hW.comp (subtract_meas A hm (S.erase i)))).trans ?_
    exact ih (S.erase i) (Finset.erase_ssubset hi)

variable {N M : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {z : c.Space}

lemma forest (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) :
    ∃ T : c.Space → c.Space, (∀ w, Euclidean.squares (T w) ≤ shortEnergy e w) ∧
      ∀ W : c.Space → ℝ≥0∞, Measurable W → (∫⁻ x, W (T x)) = ∫⁻ x, W x := by
  let r := retainedIndex hz e
  let y := coordinates e
  let U := c.retained (Subtype.val ∘ e)
  have h (i : c.I) : ∃ j, y (r i) 1 < y j 1 ∧ ‖y j-y (r i)‖ ≤ 13/10*aLJ := by
    have hi : ¬anchors e (r i) := by
      unfold anchors r
      rw [Pinned.retained_index_val]
      exact i.2
    obtain ⟨ν,hν⟩ := (kept_buffer f hz e).center hi
    obtain ⟨k,hk,_⟩ := hν.two_up
    exact ⟨ν k,hk,(hν.norm_le le_rfl k).trans (by linarith [aLJ_pos])⟩
  choose j hj hj' using h
  let A := fun (i : c.I) (w : c.Space) => U w (j i)
  let rank := fun i => y (r i) 1
  refine ⟨subtract A Finset.univ,fun w => ?_,fun W hW => triangular rank A
    (fun i => (measurable_pi_apply (j i)).comp U.continuous.measurable) ?_ _ hW⟩
  · let g := fun k => ∑ l, short y (U w) k l
    have hg : ∑ i, g (r i) ≤ ∑ k, g k := by
      rw [← Finset.sum_image r.injective.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => short_nn _ _ _ _
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hg
    have h₁ : short y (U w) (r i) (j i) ≤ g (r i) :=
      Finset.single_le_sum (f := short y (U w) (r i)) (fun _ _ => short_nn _ _ _ _) (Finset.mem_univ _)
    rw [short,ite_eq_left (hj' i),show U w (r i) = w i from Pinned.retained_free hz e w i,
      norm_sub_rev] at h₁
    simpa only [subtract,Finset.mem_univ,ite_true] using h₁
  · intro i x v h
    by_cases hmem : j i ∈ range r
    · obtain ⟨k,hk⟩ := hmem
      unfold A U
      rw [← hk,Pinned.retained_free hz e x k,Pinned.retained_free hz e v k]
      exact h k (by unfold rank; rw [hk]; exact hj i)
    exact (Pinned.retained_fixed hz e x _ hmem).trans (Pinned.retained_fixed hz e v _ hmem).symm

lemma forest_gauss (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) {b : ℝ} (hb : 0 < b) :
    (∫⁻ w, ee (-(b*shortEnergy e w))) ≤ ee (c.l * Real.log (Real.pi/b)) := by
  obtain ⟨T,hT,h⟩ := forest f hz e
  let W := fun x : c.Space => ee (-(b*Euclidean.squares x))
  have hW : Measurable W := (Euclidean.squares_cont.measurable.const_mul b).neg.exp.ennreal_ofReal
  refine (lintegral_mono fun x => ee_mono (neg_le_neg (mul_le_mul_of_nonneg_left
    (hT x) hb.le))).trans ((h W hW).le.trans ?_)
  have hi := Euclidean.gauss_integrable (I := c.I) hb
  have hp : 0 < ∫ x : c.Space, Euclidean.gauss b x :=
    integral_pos_of_integrable_nonneg_nonzero
      (by have := Euclidean.squares_cont (I := c.I); unfold Euclidean.gauss; fun_prop)
      hi (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  change (∫⁻ x : c.Space, ENNReal.ofReal (Euclidean.gauss b x)) ≤
    ee (Fintype.card c.I * Real.log (Real.pi/b))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le),
    ← Euclidean.log_gauss c.I hb,ee,Real.exp_log hp]

end LJ.Exp.Finite.Exact
