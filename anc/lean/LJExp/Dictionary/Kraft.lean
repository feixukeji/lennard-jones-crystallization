import LJExp.Labels.Main

/-! # Binary weights on a fixed finite set of labels

`Comparison.Slices` indexes families by all natural numbers. Extend
the weight and the class by zero and the empty set on unused indices.
-/

open Function Set MeasureTheory InformationTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ

variable {ι : Type} [Fintype ι] {K : ι → Prop}

abbrev Words (K : ι → Prop) := Set.range (Labels.word (K := K))

lemma prefix_free (K : ι → Prop) : IsPrefixFree (Words K) := by
  by_cases h : Labels.kCount K = 0
  · rintro _ ⟨p,rfl⟩ _ ⟨p',rfl⟩ _
    simp [Labels.word,h]
  · have e : Labels.word (K := K) = Labels.bits := by funext w; simp [Labels.word,h]
    rw [Words,e]; exact Labels.prefix_bits K

def price (w : Labels.Bits) : ℝ := w.length * Real.log 2
def mass (w : Labels.Bits) : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^w.length)

lemma mass_exp (w : Labels.Bits) (u : ℝ) :
    ENNReal.ofReal (Real.exp (u - price w)) = mass w * ENNReal.ofReal (Real.exp u) := by
  rw [price,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2),
    div_eq_mul_inv,mul_comm,← inv_pow,← one_div,ENNReal.ofReal_mul (by positivity)]
  rfl

theorem kraft (K : ι → Prop) : (∑' w : Words K, mass w.val) ≤ 1 := by
  have hs : Summable (fun w : Words K => (1/2 : ℝ)^w.val.length) := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using
      (prefix_free K).summable_one_div_card_pow_length
  have h : ∑' w : Words K, (1/2 : ℝ)^w.val.length ≤ 1 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using
      (prefix_free K).tsum_one_div_card_pow_length_le_one
  unfold mass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one

lemma enumerate {E : Type} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ≥0∞} {U : ℝ}
    {A : Set E} (W : Words K → Set E) (hA : A ⊆ ⋃ i, W i)
    (h : ∀ i, ∫⁻ z in W i, f z ∂μ ≤ ENNReal.ofReal (Real.exp (U-price i.val))) :
    ∃ (V : ℕ → Set E) (w : ℕ → ℝ≥0∞), A ⊆ ⋃ i, V i ∧ (∑' i, w i) ≤ 1 ∧
      ∀ i, ∫⁻ z in V i, f z ∂μ ≤ w i * ENNReal.ofReal (Real.exp U) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Words K)
  let V := Function.extend e W (fun _ => ∅)
  let w := Function.extend e (fun i => mass i.val) (fun _ => (0 : ℝ≥0∞))
  have h0 (j) (hj : j ∉ Set.range e) : V j = ∅ ∧ w j = 0 :=
    ⟨Function.extend_apply' _ _ j hj,Function.extend_apply' _ _ j hj⟩
  refine ⟨V,w,hA.trans ?_,?_,?_⟩
  · exact iUnion_subset fun i => subset_iUnion_of_subset (e i) (by
      unfold V; rw [he.extend_apply])
  · have hs : Function.support w ⊆ Set.range e := fun j hj => by
      by_contra hn; exact hj (h0 j hn).2
    rw [← he.tsum_eq hs]
    simpa only [w,he.extend_apply] using kraft K
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hi
      simpa only [V,w,he.extend_apply,mass_exp] using h i
    · rw [(h0 i hi).1]
      simp

end LJ.Exp.Dictionary
