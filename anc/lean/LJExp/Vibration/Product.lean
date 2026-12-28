import LJExp.Vibration.Moment
import LJExp.Vibration.Blocks

/-! # Independent periodic blocks, as a density on one larger torus -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {M N P : ℕ} [NeZero M] [NeZero N] [NeZero P]
variable {m n κ β ℓ B : ℝ} {χ : ℝ → ℝ}

/-- The finite-integral estimates used by the tiling argument. -/
structure Bounds (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ B : ℝ) (M : ℕ) [NeZero M] : Prop where
  cont : Continuous (weight m n χ κ β ℓ M)
  integrable : Integrable (weight m n χ κ β ℓ M)
  pos : 0 < Z m n χ κ β ℓ M
  point : ∀ i : Tor M,
    Integrable (fun u => weight m n χ κ β ℓ M u * ‖u i‖ ^ 2) ∧
    (∫ u, weight m n χ κ β ℓ M u * ‖u i‖ ^ 2) ≤ B * Z m n χ κ β ℓ M

lemma card_tor (M : ℕ) [NeZero M] : Fintype.card (Tor M) = M ^ 2 := by
  simp [Tor, ZMod.card, pow_two]

private lemma preserve_uncurry (ι ν : Type) [Fintype ι] [Fintype ν] :
    MeasurePreserving (MeasurableEquiv.curry ι ν Plane).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry ι ν Plane).symm.measurable, ?_⟩
  symm
  rw [volume_pi]
  apply Measure.pi_eq
  intro s _
  have e : (MeasurableEquiv.curry ι ν Plane).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i : ι => univ.pi (fun j : ν => s (i,j))) := by
    ext u
    simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rfl
  rw [MeasurableEquiv.map_apply, e, volume_pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

def blocks (h : N * M = P) : (Tor P → Plane) ≃ᵐ (Tor N → Tor M → Plane) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Plane) (join h)).symm.trans
    (MeasurableEquiv.curry _ _ Plane)

lemma blocks_eq (h : N * M = P) (u : Tor P → Plane) : blocks h u = block h u := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => Plane) (join h)
  obtain ⟨x, rfl⟩ := T.surjective u
  have he : blocks h (T x) = MeasurableEquiv.curry _ _ Plane x := by
    change MeasurableEquiv.curry _ _ Plane (T.symm (T x)) = _
    rw [T.symm_apply_apply]
  rw [he]
  funext i j
  exact (Equiv.piCongrLeft_apply_apply (P := fun _ => Plane) (join h) x (i,j)).symm

lemma preserve_blocks (h : N * M = P) : MeasurePreserving (blocks h) volume volume :=
  ((preserve_uncurry (Tor N) (Tor M)).symm _).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => Plane) (join h)).symm _)

private lemma product_calc (h : N * M = P) (f : Tor N → (Tor M → Plane) → ℝ)
    (hi : ∀ i, Integrable (f i)) :
    Integrable (fun u => ∏ i, f i (block h u i)) ∧
    (∫ u, ∏ i, f i (block h u i)) = ∏ i, ∫ x, f i x := by
  have h₁ := ((preserve_blocks h).integrable_comp_emb (blocks h).measurableEmbedding).mpr
    (Integrable.fintype_prod (μ := fun _ => volume) hi)
  have h₂ := ((preserve_blocks h).integral_comp' (fun u => ∏ i, f i (u i))).trans
    (integral_fintype_prod_volume_eq_prod f)
  simpa only [Function.comp_def, blocks_eq] using And.intro h₁ h₂

def pdf (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] (u : Tor M → Plane) :=
  weight m n χ κ β ℓ M u / Z m n χ κ β ℓ M

def productPdf (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (h : N * M = P) (u : Tor P → Plane) :=
  ∏ i, pdf m n χ κ β ℓ M (block h u i)

def blockEnergy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (h : N * M = P) (u : Tor P → Plane) :=
  ∑ i, energy m n χ κ β ℓ M (block h u i)

def law (w : (Tor P → Plane) → ℝ) := volume.withDensity fun u => ENNReal.ofReal (w u)

lemma law_calc {w g : (Tor P → Plane) → ℝ} (hw : Measurable w) (hp : ∀ u, 0 < w u)
    (hi : Integrable (fun u => w u * g u)) :
    Integrable g (law w) ∧ (∫ u, g u ∂law w) = ∫ u, w u * g u := by
  have h : ∀ᵐ u, ENNReal.ofReal (w u) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [law, integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal h,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal h]
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]
  exact ⟨hi, trivial⟩

lemma Bounds.normalized (hb : Bounds m n χ κ β ℓ B M) :
    Integrable (pdf m n χ κ β ℓ M) ∧ (∫ u, pdf m n χ κ β ℓ M u) = 1 := by
  refine ⟨hb.integrable.div_const _, ?_⟩
  unfold pdf
  rw [integral_div]
  exact div_self hb.pos.ne'

lemma Bounds.product (hb : Bounds m n χ κ β ℓ B M) (h : N * M = P) :
    Integrable (productPdf m n χ κ β ℓ h) ∧ (∫ u, productPdf m n χ κ β ℓ h u) = 1 := by
  have e := product_calc h (fun _ => pdf m n χ κ β ℓ M) (fun _ => hb.normalized.1)
  simp only [hb.normalized.2, Finset.prod_const_one] at e
  exact e

lemma Bounds.meas (hb : Bounds m n χ κ β ℓ B M) (h : N * M = P) :
    Measurable (productPdf m n χ κ β ℓ h) := by
  exact Finset.measurable_fun_prod _ fun i _ => (hb.cont.measurable.div_const _).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (join h (i,j)))

lemma Bounds.product_pos (hb : Bounds m n χ κ β ℓ B M) (h : N * M = P) (u : Tor P → Plane) :
    0 < productPdf m n χ κ β ℓ h u :=
  Finset.prod_pos fun _ _ => div_pos (Real.exp_pos _) hb.pos

lemma Bounds.product_eq (hb : Bounds m n χ κ β ℓ B M) (h : N * M = P) (u : Tor P → Plane) :
    productPdf m n χ κ β ℓ h u =
      Real.exp (-blockEnergy m n χ κ β ℓ h u - (P : ℝ) ^ 2 * free m n χ κ β ℓ M) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have he : (P : ℝ) ^ 2 * free m n χ κ β ℓ M =
      ((N ^ 2 : ℕ) : ℝ) * Real.log (Z m n χ κ β ℓ M) := by
    rw [free, ← h]; push_cast; field_simp
  unfold productPdf pdf weight blockEnergy
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.prod_const,
    Finset.card_univ, card_tor, he, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hb.pos]

lemma Bounds.site (hb : Bounds m n χ κ β ℓ B M) (h : N * M = P) (a : Tor P) :
    Integrable (fun u => ‖u a‖ ^ 2) (law (productPdf m n χ κ β ℓ h)) ∧
    (∫ u, ‖u a‖ ^ 2 ∂law (productPdf m n χ κ β ℓ h)) ≤ B := by
  classical
  obtain ⟨⟨i,j⟩, rfl⟩ := (join h).surjective a
  let f := fun b : Tor N => fun u : Tor M → Plane =>
    pdf m n χ κ β ℓ M u * (if b = i then ‖u j‖ ^ 2 else 1)
  have hi (b) : Integrable (f b) := by
    by_cases hbi : b = i
    · simp only [f, hbi, ite_true, pdf, div_mul_eq_mul_div]
      exact (hb.point j).1.div_const _
    · simpa only [f, hbi, ite_false, mul_one] using hb.normalized.1
  have h₁ := product_calc h f hi
  have e (u) : ∏ b, f b (block h u b) =
      productPdf m n χ κ β ℓ h u * ‖u (join h (i,j))‖ ^ 2 := by
    unfold f
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rfl
  simp only [e] at h₁
  obtain ⟨i₁, i₂⟩ := law_calc (g := fun u => ‖u (join h (i,j))‖ ^ 2)
    (hb.meas h) (hb.product_pos h) h₁.1
  refine ⟨i₁, ?_⟩
  rw [i₂, h₁.2, Finset.prod_eq_single i]
  · simp only [f, ite_true, pdf, div_mul_eq_mul_div]
    rw [integral_div, div_le_iff₀ hb.pos]
    exact (hb.point j).2
  · intro b _ hbi
    simpa only [f, hbi, ite_false, mul_one] using hb.normalized.2
  · simp

end
end LJ.Exp.Vibration
