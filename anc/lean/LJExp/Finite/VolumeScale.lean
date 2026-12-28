import LJExp.Finite.BondOrder

/-!
# Changing length and energy units in the volume upper bound

`raw` is the ordered configuration integral. The factorial is removed exactly
once, by `lz_upper`. All the upper bounds are evaluated at `β/2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.Finite

open Low (Ens LZ Site)
open LowStatement (confs)

variable {N : ℕ} {β A B a ℓ c u L : ℝ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}

noncomputable def raw (u : ℝ) (Λ : Set Plane) {N : ℕ} (d : (Fin N → Plane) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-u * d x))

def rescaledBox (ℓ : ℝ) (Λ : Set Plane) : Set Plane := {z | physical ℓ z ∈ Λ}

lemma phys_measurable (a : ℝ) : Measurable (fun x : Fin N → Plane => physical a ∘ x) := by
  change Measurable (fun x : Fin N → Plane => (a / aLJ) • x)
  exact measurable_const_smul _

lemma phys_lattice (a : ℝ) (p : Site) : physical a (triPoint aLJ p) = triPoint a p := by
  rw [physical, ← Low.triPoint_scale, div_mul_cancel₀ _ aLJ_pos.ne']

lemma raw_scale (hℓ : 0 < ℓ) (hu : 0 ≤ u) {D d : (Fin N → Plane) → ℝ}
    (h : ∀ᵐ x ∂volume, d (Gen.resc ℓ x) ≤ A * D x) :
    raw (u * A) Λ D ≤ ENNReal.ofReal (((ℓ / aLJ) ^ 2) ^ N) * raw u (rescaledBox ℓ Λ) d := by
  have h0 := div_pos aLJ_pos hℓ
  let G := fun x => ENNReal.ofReal (Real.exp (-u * d x))
  have h1 : raw (u * A) Λ D ≤ ∫⁻ x in univ.pi (fun _ : Fin N => Λ), G ((aLJ / ℓ) • x) := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with x hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    change -(u * A) * D x ≤ -u * d (Gen.resc ℓ x)
    linarith [mul_le_mul_of_nonneg_left hx hu]
  rw [Local.lintegral_scale h0, ← inv_pow, inv_div] at h1
  exact h1

lemma raw_to_lz (hE : Ens Λ U c) (hβ : 0 < β) (hB : 0 < B)
    (h : raw (β / 2) Λ (fun x => U x - c) ≤
      ENNReal.ofReal ((B * N / β) ^ N * Real.exp L)) :
    LZ Λ U c (β / 2) ≤ N * (B + 1 - Real.log β) + L := by
  have h₁ := Local.pow_fact (N := N) hB hβ (L := B + 1) (by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp B]) (Real.exp_pos _).le)
  refine hE.LZ_le (by positivity) ?_
  rw [Low.confs_eq_pi, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff
    (by exact_mod_cast N.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  refine h.trans ?_
  rw [mul_comm _ (N.factorial : ℝ≥0∞), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), Real.exp_add, Real.exp_nat_mul, Real.exp_sub,
    Real.exp_log hβ, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)

/-- `A` is the energy conversion factor, `a` a uniform upper bound on the
spacing. The two factors of length come from the Jacobian in dimension two. -/
lemma lz_upper (hE : Ens Λ U c) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hℓ : 0 < ℓ) (ha : ℓ ≤ a) {d : (Fin N → Plane) → ℝ}
    (hcomp : ∀ᵐ x ∂volume, d (Gen.resc ℓ x) ≤ A * (U x - c))
    (hvol : raw (β / (2 * A)) (rescaledBox ℓ Λ) d ≤
      ENNReal.ofReal ((B * N / (β / (2 * A))) ^ N * Real.exp L)) :
    LZ Λ U c (β / 2) ≤ N * ((a / aLJ) ^ 2 * B * (2 * A) + 1 - Real.log β) + L := by
  have ha0 := hℓ.trans_le ha
  have ha' := aLJ_pos
  have h := raw_scale (Λ := Λ) hℓ (u := β / (2 * A)) (by positivity) hcomp
  rw [show β / (2 * A) * A = β / 2 by field_simp] at h
  refine raw_to_lz hE hβ (by positivity) (h.trans ((mul_le_mul_right hvol _).trans ?_))
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
    (Real.exp_pos _).le)
  rw [div_div_eq_mul_div]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ha ha'.le) 2) (by positivity)).trans (le_of_eq (by ring))

lemma half_scale (hA : 0 < A) (hb : 2e10 * (2 * A) ≤ β) : 2e10 ≤ β / (2 * A) :=
  (le_div_iff₀ (by positivity)).mpr hb

lemma scaled_cells {M : Finset Site} (hℓ : 0 < ℓ)
    (h : ∀ z ∈ Λ, Local.cellIdx (ℓ / 2) z ∈ M) :
    ∀ z ∈ rescaledBox ℓ Λ, Local.cellIdx (aLJ / 2) z ∈ M := by
  intro z hz
  have ha := aLJ_pos
  have he : Local.cellIdx (ℓ / 2) (physical ℓ z) = Local.cellIdx (aLJ / 2) z := by
    have e : ∀ x : ℝ, ℓ / aLJ * x / (ℓ / 2) = x / (aLJ / 2) := fun x => by field_simp
    simp only [Local.cellIdx, physical, PiLp.smul_apply, smul_eq_mul, e]
  exact he ▸ h _ (show physical ℓ z ∈ Λ from hz)

lemma plane_volume {M : Finset Site} (hM : ∀ z ∈ Λ, Local.cellIdx (aLJ / 2) z ∈ M)
    {D : ℝ} (hcount : (M.card : ℝ) ≤ D * N)
    (Z : Set Site) {d : (Fin N → Plane) → ℝ} (hd : Measurable d)
    {ok : (Fin N → Plane) → Prop} (hok : volume {x | ¬ ok x} = 0)
    (h : ∀ x, ok x → VolBounds ⊥ (triPoint aLJ '' Z) x (d x))
    (hu : 2e10 ≤ u) :
    raw u Λ d ≤ ENNReal.ofReal ((D * (2 * 65 ^ 6 * 1.545 / 2) * N / u) ^ N * Real.exp 0) := by
  have hu0 : 0 < u := by norm_num at hu; linarith
  have h1 := (Local.flatSetup Z Λ M hM 16 (Or.inl rfl) d hd ok hok
    (fun x hx => (h x hx).bonds) (fun x hx => (h x hx).bad)).volume_le hu
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  change ((M.card : ℝ) * (2 * (49 + ((16 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * u)))) ^ N *
    _ ^ 0 ≤ _
  rw [pow_zero, Real.exp_zero, mul_one, mul_one]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans (le_of_eq ?_)
  push_cast
  ring

end LJ.Exp.Finite
