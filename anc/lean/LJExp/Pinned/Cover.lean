import LJExp.Vibration.Main
import Mathlib.MeasureTheory.Integral.Marginal

/-! # A fractional cover by translates of any nonempty subset

Apply Hölder separately at each coordinate. Each translated set has the
same integral, and each coordinate occurs exactly `|S|` times. No entropy
or regularity of conditional densities is required.
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma step (A : Finset J) {p : ℝ} (hp : 0 ≤ p) (hA : A.card * p = 1)
    (f : J → Plane → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (g : J → ℝ≥0∞)
    (h₁ : ∀ j ∈ A, (∫⁻ z, f j z) = g j) (h₂ : ∀ j ∉ A, ∀ z, f j z = g j) :
    ∫⁻ z, ∏ j, f j z ^ p ≤ ∏ j, g j ^ p := by
  have e (z) : ∏ j, f j z ^ p = (∏ j ∈ A, f j z ^ p) * ∏ j ∈ Aᶜ, g j ^ p := by
    rw [← prod_mul_prod_compl A]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [h₂ j (mem_compl.mp hj)])
  simp only [e]
  rw [lintegral_mul_const _ (Finset.measurable_fun_prod _ (fun j _ => (hf j).pow_const _)),
    ← prod_mul_prod_compl A (fun j => g j ^ p)]
  refine mul_le_mul_left (le_trans (ENNReal.lintegral_prod_norm_pow_le A
    (f := f) (p := fun _ => p) (fun j _ => (hf j).aemeasurable)
    (by rw [sum_const,nsmul_eq_mul,hA]) (fun _ _ => hp)) ?_) _
  exact le_of_eq (prod_congr rfl (fun j hj => by rw [h₁ j hj]))

omit [Fintype I] in
private lemma cover_aux (S : J → Finset I) (f : J → (I → Plane) → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j))
    (hdep : ∀ j i, i ∉ S j → ∀ (x : I → Plane) z, f j (Function.update x i z) = f j x)
    {p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ i, ((univ.filter (fun j => i ∈ S j)).card : ℝ) * p = 1)
    (s : Finset I) (x : I → Plane) :
    (∫⋯∫⁻_s, fun y => ∏ j, f j y ^ p ∂(fun _ => volume)) x ≤
      ∏ j, ((∫⋯∫⁻_(s ∩ S j), f j ∂(fun _ => volume)) x) ^ p := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    have hm : Measurable fun y => ∏ j, f j y ^ p :=
      Finset.measurable_fun_prod _ fun j _ => (hf j).pow_const _
    rw [lmarginal_insert _ hm hi]
    refine (lintegral_mono (fun z => ih (Function.update x i z))).trans ?_
    refine step _ hp (hS i) _ ?_ _ ?_ ?_
    · intro j
      exact ((hf j).lmarginal (fun _ => volume)).comp (measurable_update _)
    · intro j hj
      have e : insert i s ∩ S j = insert i (s ∩ S j) := by
        have h := (mem_filter.mp hj).2
        ext k; simp only [mem_inter, mem_insert]; grind
      rw [e, lmarginal_insert _ (hf j) (fun h => hi (mem_inter.mp h).1)]
    · intro j hj z
      have hn : i ∉ S j := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
      have e : insert i s ∩ S j = s ∩ S j := by
        ext k; simp only [mem_inter, mem_insert]; grind
      rw [e, lmarginal_update_of_notMem (hf j) (fun h => hi (mem_inter.mp h).1)]
      exact congrArg (fun g => (∫⋯∫⁻_(s ∩ S j), g ∂(fun _ => volume)) x)
        (funext fun y => hdep j i hn y z)

theorem fractional_cover (e : J → I → I) (he : ∀ j, Function.Injective (e j))
    (he' : ∀ i, Function.Bijective fun j => e j i)
    (P : I → Prop) [DecidablePred P] [Nonempty (Subtype P)]
    (f : (Subtype P → Plane) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : I → Plane, ∏ j, f (fun i => x (e j i.1)) ^ (Fintype.card (Subtype P) : ℝ)⁻¹ ≤
      ∏ _ : J, (∫⁻ u, f u) ^ (Fintype.card (Subtype P) : ℝ)⁻¹ := by
  let a (j : J) (i : Subtype P) := e j i.1
  let S := fun j => univ.image (a j)
  have ha (j) : Function.Injective (a j) := (he j).comp Subtype.val_injective
  have hS (i : I) : ((univ.filter (fun j => i ∈ S j)).card : ℝ) *
      (Fintype.card (Subtype P) : ℝ)⁻¹ = 1 := by
    let g := fun t : Subtype P => (Equiv.ofBijective _ (he' t.1)).symm i
    have hg (t) : e (g t) t.1 = i := (Equiv.ofBijective _ (he' t.1)).apply_symm_apply i
    have hinj : Function.Injective g := by
      intro t u h
      exact Subtype.ext (he (g u) (by rw [← h, hg, h, hg]))
    have hs : univ.filter (fun j => i ∈ S j) = univ.image g := by
      ext j
      simp only [mem_filter, mem_univ, true_and, S, mem_image, a]
      exact ⟨fun ⟨t,h⟩ => ⟨t,(he' t.1).1 ((hg t).trans h.symm)⟩,
        by rintro ⟨t,rfl⟩; exact ⟨t,hg t⟩⟩
    rw [hs,card_image_of_injective _ hinj, card_univ,mul_inv_cancel₀ (by positivity)]
  let F := fun j (x : I → Plane) => f (fun i => x (a j i))
  have hm (j) : Measurable (F j) := hf.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hd (j i) (hi : i ∉ S j) (x : I → Plane) (z) :
      F j (Function.update x i z) = F j x := by
    refine congrArg f (funext fun t => Function.update_of_ne ?_ _ _)
    exact fun h => hi (mem_image.mpr ⟨t,mem_univ _,h⟩)
  have h := cover_aux S F hm hd (by positivity) hS univ 0
  simp only [lmarginal_univ, univ_inter] at h
  refine h.trans_eq (prod_congr rfl fun j _ => ?_)
  have e₁ := lmarginal_image (X := fun _ : I => Plane) (μ := fun _ => volume)
    (ha j) univ hf 0
  rw [lmarginal_univ] at e₁
  exact congrArg (· ^ (Fintype.card (Subtype P) : ℝ)⁻¹) e₁

end LJ.Exp.Pinned
