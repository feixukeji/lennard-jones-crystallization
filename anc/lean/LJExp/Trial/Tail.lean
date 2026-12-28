import LJExp.Trial.Labels

/-! # A sublinear margin for the trial block

Reflection centres each signed coordinate. The point moment gives integrability,
and the midpoint estimate gives a Gaussian tail on the scale `M^(1/3)`.
Consequently a margin of order `M^(2/3)` works simultaneously at every site.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Trial
open LJ Vibration Transport

variable {M : ℕ} [NeZero M] {m n β κ ℓ c R B : ℝ} {χ : ℝ → ℝ}

def margin (M : ℕ) := (M : ℝ) ^ (2 / 3 : ℝ)

lemma margin_one (M : ℕ) [NeZero M] : 1 ≤ margin M :=
  Real.one_le_rpow (by exact_mod_cast NeZero.one_le) (by norm_num)

def small (M : ℕ) (R : ℝ) := {u : Tor M → Plane | ∀ i, ‖u i‖ ≤ 2 * R}

lemma measurable_small (M : ℕ) [NeZero M] (R : ℝ) : MeasurableSet (small M R) := by
  simp only [small, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const

private def obs (i : Tor M) (j : Fin 2) (s : Bool) (u : Tor M → Plane) : ℝ :=
  if s then u i j else -u i j

private lemma coord_tail (hc : 0 < c) (hR : 0 ≤ R)
    (hE : Continuous (Vibration.energy m n χ κ β ℓ M)) (h : Bounds m n χ κ β ℓ B M)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (i : Tor M) (j : Fin 2) (s : Bool) :
    ∫ u in {u | R ≤ obs i j s u}, weight m n χ κ β ℓ M u ≤
      Real.exp (-pen c M * R ^ 2) * Z m n χ κ β ℓ M := by
  have ho : Continuous (obs i j s) := by unfold obs; cases s <;> simp <;> fun_prop
  let W := weight m n χ κ β ℓ M
  let f := fun u => obs i j s u * W u
  have hi : Integrable f := by
    refine (h.integrable.fun_add (h.point i).1).mono' (ho.mul h.cont).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have h₁ : |obs i j s u| ≤ ‖u i‖ := by
      cases s <;> simpa [obs] using Local.abs_coord_le (u i) j
    have h₂ : |obs i j s u| ≤ 1 + ‖u i‖ ^ 2 := by nlinarith [sq_nonneg (‖u i‖ - 1)]
    have hw : 0 ≤ W u := (Real.exp_pos _).le
    change ‖obs i j s u * W u‖ ≤ W u + W u * ‖u i‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_right h₂ hw).trans_eq (by ring)
  have hz : ∫ u, f u = 0 := by
    have he (u) : f (reflect i u) = -f u := by
      unfold f W weight
      rw [energy_reflect]
      cases s <;> simp [obs, reflect]
    have h₁ := integral_reflect i f
    simp only [he, integral_neg] at h₁
    linarith
  refine upper_tail hE ho h.integrable hi hz (pen_pos hc M) hR (fun x y => ?_)
  have e : (obs i j s x - obs i j s y) ^ 2 = (x i j - y i j) ^ 2 := by
    cases s <;> simp [obs]
    ring
  rw [e]
  exact energy_mid hc hs i j x y

private lemma union_bound {E J : Type} [MeasurableSpace E] [Fintype J] {ν : Measure E}
    {w : E → ℝ} (hi : Integrable w ν) (hp : ∀ x, 0 ≤ w x) (T : J → Set E)
    {S : Set E} (hs : S ⊆ ⋃ j, T j) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j, ∫ x in T j, w x ∂ν ≤ D) :
    ∫ x in S, w x ∂ν ≤ Fintype.card J * D := by
  have e (s : Set E) := ofReal_integral_eq_lintegral_ofReal
    (hi.integrableOn (s := s)) (ae_of_all _ hp)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), e, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine ((lintegral_mono_set hs).trans (lintegral_iUnion_le T _)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun j _ => by rw [← e]; exact ENNReal.ofReal_le_ofReal (h j)

theorem bad_sites (hc : 0 < c) (hR : 0 ≤ R)
    (hE : Continuous (Vibration.energy m n χ κ β ℓ M)) (h : Bounds m n χ κ β ℓ B M)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u) :
    ∫ u in (small M R)ᶜ, weight m n χ κ β ℓ M u ≤
      4 * (M : ℝ) ^ 2 * Real.exp (-pen c M * R ^ 2) * Z m n χ κ β ℓ M := by
  let J := Tor M × Fin 2 × Bool
  let T := fun j : J => {u | R ≤ obs j.1 j.2.1 j.2.2 u}
  have hJ : (Fintype.card J : ℝ) = 4 * (M : ℝ) ^ 2 := by
    simp [J, Tor, ZMod.card]; ring
  rw [← hJ, mul_assoc]
  refine union_bound h.integrable (fun _ => (Real.exp_pos _).le) T ?_
    (mul_nonneg (Real.exp_pos _).le h.pos.le) fun j => coord_tail hc hR hE h hs _ _ _
  intro u hu
  by_contra h₁
  apply hu
  intro i
  apply Local.norm_le_of_coord
  intro j
  have h₂ : u i j < R := lt_of_not_ge fun he => h₁ (mem_iUnion.mpr ⟨(i,j,true), he⟩)
  have h₃ : -u i j < R := lt_of_not_ge fun he => h₁ (mem_iUnion.mpr ⟨(i,j,false), he⟩)
  exact abs_le.mpr ⟨by linarith, h₂.le⟩

lemma margin_tail (hc : 0 < c) : ∀ᶠ M : ℕ in atTop,
    4 * (M : ℝ) ^ 2 * Real.exp (-pen c M * margin M ^ 2) ≤ 1 / 4 := by
  have ht : Tendsto margin atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (min c 1 / 32)
    (by positivity)).comp ht).const_mul 4
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_gt_atTop 0] with M he hM
  have h₁ : margin M ^ (3 : ℝ) = (M : ℝ) ^ 2 := by
    rw [margin, ← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * 3 = 2 by norm_num,
      Real.rpow_two]
  have h₂ : -pen c M * margin M ^ 2 = -(min c 1 / 32) * margin M := by
    have hp : 0 < margin M := by unfold margin; positivity
    change -(min c 1 / (32 * margin M)) * _ = _
    field_simp
  simp only [Function.comp_apply, h₁] at he
  rwa [h₂, mul_assoc]

end LJ.Exp.Trial
