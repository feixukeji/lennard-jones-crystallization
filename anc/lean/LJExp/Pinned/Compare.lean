import LJExp.Pinned.Test

/-! # Conditional comparison for an arbitrary free set

The free set and its complement need not be connected. There must be
at least one fixed coordinate in the massless application.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] (P : Tor M → Prop) [DecidablePred P]

abbrev outside (P : Tor M → Prop) := fun i => ¬ P i

def splice (x : Field P) (y : Field (outside P)) (i : Tor M) : Plane :=
  if h : P i then x ⟨i,h⟩ else y ⟨i,h⟩

def extend (x : Field P) := splice P x 0

omit [NeZero M] in
lemma extend_in (x : Field P) (i : Tor M) (h : P i) : extend P x i = x ⟨i,h⟩ := by
  simp [extend,splice,h]

omit [NeZero M] in
lemma extend_out (x : Field P) (i : Tor M) (h : ¬P i) : extend P x i = 0 := by
  simp [extend,splice,h]

lemma count_add : count P + count (outside P) = (M:ℝ)^2 := by
  have h := Fintype.card_subtype_le P
  unfold count outside
  rw [← Nat.cast_add,Fintype.card_subtype_compl,Nat.add_sub_of_le h,card_tor,Nat.cast_pow]

lemma split_integral {f : (Tor M → Plane) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Field P, ∫⁻ y : Field (outside P), f (splice P x y)) = ∫⁻ u, f u := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Tor M => Plane) P
  have he : MeasurePreserving e.symm
      ((volume : Measure (Field P)).prod (volume : Measure (Field (outside P)))) volume :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Tor M => (volume : Measure Plane)) P).symm _
  rw [he.lintegral_map_equiv,lintegral_prod (fun z => f (e.symm z))
    (hf.comp e.symm.measurable).aemeasurable]
  rfl

variable [Nonempty (Subtype (outside P))]

/-- An averaged energy comparison with two additive costs suffices to remove
the entire complement. `D` is the cost for the reference law; `C` is the
cost for the candidate law. The tilt drops out with the correct sign. -/
theorem compare_to {T S : (Tor M → Plane) → ℝ} {K : Field P → ℝ}
    {B D C E : ℝ} {Y : (Tor M → Plane) → ℝ} {X : Field P → ℝ}
    (h : Moments T B) (hs' : Measurable S)
    (hS : (∫⁻ u, ee (-S u)) ≤ ee (Real.log (part T) + E)) (L : Field P →L[ℝ] ℝ)
    (hk : Moments (fun x => K x + L x) B)
    (hl : Mean (density (fun x => K x + L x)) (fun x => -L x) 0)
    (hx : Mean (density (fun x => K x + L x)) X (C * part (fun x => K x + L x)))
    (hy : Mean (density T) Y ((M:ℝ)^2 * D * part T))
    (hs : ∀ x u, ∑ t, S (splice P x (take (outside P) t u)) ≤
      count (outside P) * T u + (M:ℝ)^2 * (K x + X x) + Y u) :
    (∫⁻ x, ee (-(K x + L x))) ≤ ee (count P * (Real.log (part T) / (M:ℝ)^2) + C + D + E) := by
  let F := Real.log (part T) / (M:ℝ)^2
  let G := fun x => ∫⁻ y, ee (-S (splice P x y))
  have hg (x) : ee (count (outside P) * F - (K x + X x) - D) ≤ G x := by
    have hc : Measurable (splice P x) := by
      refine measurable_pi_iff.mpr fun i => ?_
      by_cases hi : P i
      · simp only [splice,hi,dite_true]; exact measurable_const
      · simp only [splice,hi,dite_false]; exact measurable_pi_apply _
    exact fill h (outside P) (hs'.comp hc) hy (hs x)
  have h₁ := hk.test ((hx.add hl).mono (le_of_eq (add_zero _))) (count (outside P)*F-D)
    (g := G) (fun x => le_trans (ee_mono (le_of_eq (by ring))) (hg x))
  have h₂ : ∫⁻ x, G x ≤ ee (Real.log (part T) + E) := by
    refine le_trans (le_of_eq (split_integral P (f := fun u => ee (-S u)) ?_)) hS
    exact (Real.measurable_exp.comp hs'.neg).ennreal_ofReal
  have h₃ := ee_le (h₁.trans h₂)
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have h₄ : (count P + count (outside P)) * F = Real.log (part T) := by
    rw [count_add]; exact mul_div_cancel₀ _ (by positivity)
  rw [hk.integral]
  apply ee_mono
  change _ ≤ count P * F + C + D + E
  linarith only [h₃,h₄]

end LJ.Exp.Pinned
