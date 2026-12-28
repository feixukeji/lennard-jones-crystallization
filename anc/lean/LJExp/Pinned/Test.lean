import LJExp.Pinned.Moments
import LJExp.Pinned.Cover

/-! # Testing a conditional integral against the complete torus

Hold the free coordinates fixed. In the remaining coordinates, test the
integral against every translate of the complete law by a fractional cover.
This subtracts the bulk contribution of the whole complement, however large.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

def ee (x : ℝ) := ENNReal.ofReal (Real.exp x)

lemma ee_mono {a b : ℝ} (h : a ≤ b) : ee a ≤ ee b := ENNReal.ofReal_le_ofReal
  (Real.exp_le_exp.mpr h)

lemma ee_le {a b : ℝ} (h : ee a ≤ ee b) : a ≤ b := Real.exp_le_exp.mp
  ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)

lemma ee_rpow (x : ℝ) {p : ℝ} (hp : 0 ≤ p) : ee x ^ p = ee (x*p) := by
  rw [ee, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp, ← Real.exp_mul, ee]

lemma ee_sum {I : Type} [Fintype I] (f : I → ℝ) :
    ee (∑ i, f i) = ∏ i, ee (f i) := by
  simp only [ee,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

variable {I : Type} [Fintype I] {J : (I → Plane) → ℝ} {B A D : ℝ}

lemma Moments.integral (h : Moments J B) :
    ∫⁻ x, ee (-J x) = ee (Real.log (part J)) := by
  rw [ee, Real.exp_log h.pos, part, ofReal_integral_eq_lintegral_ofReal h.int
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  rfl

lemma Moments.test (h : Moments J B) {cost : (I → Plane) → ℝ}
    (hc : Mean (density J) cost (D * part J)) (A : ℝ)
    {g : (I → Plane) → ℝ≥0∞} (hg : ∀ x, ee (A - J x - cost x) ≤ g x) :
    ee (A + Real.log (part J) - D) ≤ ∫⁻ x, g x := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-J x)) :=
    h.cont.neg.rexp.measurable.ennreal_ofReal
  have hn : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-J x)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨hi,hle⟩ := hc
  rw [density,integrable_withDensity_iff_integrable_smul' hm hn] at hi
  rw [density,integral_withDensity_eq_integral_toReal_smul hm hn] at hle
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at hi hle
  let f := fun x => Real.exp (A-D) * ((D+1) * Real.exp (-J x) - Real.exp (-J x) * cost x)
  have hf : Integrable f := ((h.int.const_mul _).sub' hi).const_mul _
  have e : Real.exp (A+Real.log (part J)-D) ≤ ∫ x, f x := by
    unfold f
    rw [integral_const_mul, integral_sub (h.int.const_mul _) hi, integral_const_mul,
      show A+Real.log (part J)-D = (A-D) + Real.log (part J) by ring,
      Real.exp_add, Real.exp_log h.pos]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold part at *
    linarith only [hle]
  have hi' : Integrable (fun x => max (f x) 0) := hf.pos_part
  refine (ENNReal.ofReal_le_ofReal (e.trans
    (integral_mono hf hi' (fun _ => le_max_left _ _)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => le_max_right _ _)]
  refine lintegral_mono fun x => le_trans ?_ (hg x)
  refine ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le)
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (D-cost x))
    (Real.exp_pos (A-D + -J x)).le
  rw [← Real.exp_add, show D-cost x+(A-D + -J x) = A-J x-cost x by ring,
    Real.exp_add (A-D) (-J x)] at h₁
  unfold f
  linarith only [h₁]

variable {M : ℕ} [NeZero M]

abbrev Field (P : Tor M → Prop) := Subtype P → Plane

def count (P : Tor M → Prop) [DecidablePred P] : ℝ := Fintype.card (Subtype P)

def take (P : Tor M → Prop) (t : Tor M) (u : Tor M → Plane) : Field P :=
  fun i => u (i.1+t)

/-- No upper integrability assumption on the candidate integrand. -/
theorem fill {T : (Tor M → Plane) → ℝ} (h : Moments T B)
    (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype P)]
    {G : Field P → ℝ} (hg : Measurable G)
    {Y : (Tor M → Plane) → ℝ} (hy : Mean (density T) Y ((M:ℝ)^2 * D * part T))
    (hs : ∀ u, ∑ t, G (take P t u) ≤ count P * T u + (M:ℝ)^2 * A + Y u) :
    ee (count P * (Real.log (part T) / (M:ℝ)^2) - A - D) ≤ ∫⁻ z, ee (-G z) := by
  let k := count P
  let N := (M:ℝ)^2
  have hk : 0 < k := by unfold k count; positivity
  have hN : 0 < N := by have := NeZero.pos M; unfold N; positivity
  let F := fun u : Tor M → Plane => ∏ t, ee (-G (take P t u)) ^ k⁻¹
  have h₁ := fractional_cover (fun t i : Tor M => i+t) (fun _ => add_left_injective _)
    (fun i => (Equiv.addLeft i).bijective) P (fun z => ee (-G z))
    (Real.measurable_exp.comp hg.neg).ennreal_ofReal
  change ∫⁻ u, F u ≤ ∏ _ : Tor M, (∫⁻ z, ee (-G z)) ^ k⁻¹ at h₁
  rw [Finset.prod_const, Finset.card_univ, card_tor, ← ENNReal.rpow_natCast,
    Nat.cast_pow, ← ENNReal.rpow_mul] at h₁
  have h₂ : Mean (density T) (fun u => k⁻¹ * Y u) (k⁻¹ * (N * D) * part T) :=
    (hy.mul (inv_pos.mpr hk).le).mono (by unfold N; exact le_of_eq (by ring))
  have h₃ : ∀ u, ee (-(k⁻¹ * (N*A)) - T u - k⁻¹ * Y u) ≤ F u := by
    intro u
    unfold F
    simp only [ee_rpow _ (inv_pos.mpr hk).le, ← ee_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
    apply ee_mono
    apply le_of_mul_le_mul_left _ hk
    rw [show k * (-(k⁻¹ * (N*A)) - T u - k⁻¹ * Y u) = -(k*T u + N*A + Y u) by
      field_simp; ring, mul_comm _ (-_ * _), mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
    exact neg_le_neg (hs u)
  have h₄ := (h.test h₂ _ h₃).trans h₁
  refine (ENNReal.rpow_le_rpow_iff (show 0 < k⁻¹ * N by positivity)).mp ?_
  rw [ee_rpow _ (by positivity)]
  refine le_trans (le_of_eq (congrArg ee ?_)) h₄
  change (k * (_ / N) - A - D) * (k⁻¹ * N) = _
  field_simp
  ring

end LJ.Exp.Pinned
