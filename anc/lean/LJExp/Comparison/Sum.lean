import LJExp.Comparison.Labels

/-!
# Summation over words and fixed coordinates in a square

For each particle number the sum over fixed coordinates gives the
factor `(1 + L² exp(-γ))^N`. If `L³ ≤ exp γ` the cost fits into a
penalty `2N/L`, leaving `exp(-N/L)` for the sum over particle numbers.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local

variable {N : ℕ} {L γ U : ℝ} {F : (Fin N → Plane) → ℝ≥0∞}

lemma binomial (N : ℕ) (z : ℝ≥0∞) :
    ∑ s : Finset (Fin N), z ^ s.card = (1 + z)^N := by
  have h := Finset.prod_one_add (f := fun _ : Fin N => z) Finset.univ
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.powerset_univ] using h.symm

def Slices (F : (Fin N → Plane) → ℝ≥0∞) (L γ U : ℝ) : Prop :=
  ∃ A : Finset (Fin N) → Set (Fin N → Plane),
    (∀ x, Function.Injective x → (∀ i, x i ∈ Local.square 0 L) → F x ≠ 0 →
      ∃ σ, reorder σ x ∈ ⋃ s, A s) ∧
    ∀ s, MeasurableSet (A s) ∧ (∀ x ∈ A s, ∀ i : s, x i ∈ Local.square 0 L) ∧
    ∀ y : s → Plane, (∀ i, y i ∈ Local.square 0 L) →
      ∃ (W : ℕ → Set (Free s → Plane)) (w : ℕ → ℝ≥0∞),
        slice s (A s) y ⊆ ⋃ i, W i ∧ (∑' i, w i) ≤ 1 ∧
        ∀ i, ∫⁻ z in W i, F ((split s).symm (y,z)) ≤
          w i * ENNReal.ofReal (Real.exp (U - γ * s.card))

theorem sum_fixed (hf : ∀ σ x, F (reorder σ x) = F x) (hL : 0 < L)
    (h : Slices F L γ U) :
    (N.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x in {x | ∀ i, x i ∈ Local.square 0 L}, F x) ≤
      ENNReal.ofReal (Real.exp U * (1 + L^2 * Real.exp (-γ))^N) := by
  obtain ⟨A,hcover,hw⟩ := h
  have hD := measurableSet_square 0 L
  refine ((orbit_bound hf hD hcover).trans (lintegral_iUnion_le A F)).trans ?_
  rw [tsum_fintype, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_one, ← binomial, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain ⟨ha,hs,hw'⟩ := hw s
  refine (word_bound s (A s) ha hD hs hw').trans_eq ?_
  rw [volume_square 0 hL.le, sub_eq_add_neg, Real.exp_add, ← neg_mul, mul_comm (-γ),
    Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (Real.exp_pos (-γ)).le,
    ENNReal.ofReal_mul (by positivity), mul_pow]
  ac_rfl

lemma sum_fixed_exp (hf : ∀ σ x, F (reorder σ x) = F x) (hL : 0 < L)
    (hs : L ^ 3 ≤ Real.exp γ) (h : Slices F L γ (U - 2*N/L)) :
    (N.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x in {x | ∀ i, x i ∈ Local.square 0 L}, F x) ≤
      ENNReal.ofReal (Real.exp U * Real.exp (-(1/L))^N) := by
  have hz : L ^ 2 * Real.exp (-γ) ≤ 1 / L := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hL]
    linarith only [hs]
  have hh : 1 + L ^ 2 * Real.exp (-γ) ≤ Real.exp (1/L) := by
    linarith only [hz, Real.add_one_le_exp (1/L)]
  refine (sum_fixed hf hL h).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh N)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma geom_le (hL : 0 < L) :
    (∑' N : ℕ, ENNReal.ofReal (Real.exp U * Real.exp (-(1/L))^N)) ≤
      ENNReal.ofReal (Real.exp (U + L)) := by
  have hp := Real.exp_pos (-(1/L))
  have hq : Real.exp (-(1/L)) < 1 := Real.exp_lt_one_iff.mpr (by simp [hL])
  have h := hasSum_geometric_of_lt_one hp.le hq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (h.summable.mul_left _),
    tsum_mul_left, h.tsum_eq, Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp L)) (Real.exp_pos _).le
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hq), Real.exp_neg]
  have h₁ := Real.add_one_le_exp (1/L)
  have h₂ : L + 1 ≤ L * Real.exp (1/L) := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ hL.le
    rw [mul_add, mul_one_div_cancel hL.ne', mul_one] at h₃
    linarith
  field_simp
  linarith

theorem sum_words {G : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞}
    (hg : ∀ N σ x, G N (reorder σ x) = G N x) (hL : 0 < L)
    (hs : L ^ 3 ≤ Real.exp γ) (h : ∀ N, Slices (G N) L γ (U - 2*N/L)) :
    poissonInt (Local.square 0 L) G ≤ ENNReal.ofReal (Real.exp (U + L - L^2)) := by
  rw [poissonInt, volume_square 0 hL.le, ENNReal.toReal_ofReal (sq_nonneg _),
    sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum ?_).trans (geom_le hL)) _
  intro N
  rw [show (univ.pi fun _ : Fin N => Local.square 0 L) =
    {x : Fin N → Plane | ∀ i, x i ∈ Local.square 0 L} by ext; simp]
  exact sum_fixed_exp (hg N) hL hs (h N)

lemma energy_perm {m n : ℝ} (hn : 2 < n) (hm : n < m) (σ : Equiv.Perm (Fin N))
    (x : Fin N → Plane) : Gen.energy m n (reorder σ x) = Gen.energy m n x := by
  rw [← Low.HF_energy hn hm, ← Low.HF_energy hn hm, reorder, Low.HF_comp]

theorem restricted_sum {m n β t R ε θ A : ℝ} (hn : 2 < n) (hm : n < m)
    (hL : 0 < L) (hs : L^3 ≤ Real.exp γ)
    (h : ∀ N, Slices (restrictedWeight m n β t R ε θ L A N) L γ (U - 2*N/L)) :
    poissonInt (Local.square 0 L) (restrictedWeight m n β t R ε θ L A) ≤
      ENNReal.ofReal (Real.exp (U + L - L^2)) := by
  refine sum_words ?_ hL hs h
  intro N σ x
  have he : cf (reorder σ x) = cf x := cf_comp x σ
  have hv (a : ℝ) : a • reorder σ x = reorder σ (a • x) := rfl
  have hg : Gen.excess m n ((Gen.spacing m n / ell m n t) • reorder σ x) =
      Gen.excess m n ((Gen.spacing m n / ell m n t) • x) := by
    rw [hv, Gen.excess, Gen.excess, energy_perm hn hm]
  rw [restrictedWeight, restrictedWeight, hg, rewardWeight, rewardWeight, he, energy_perm hn hm]

end LJ.Exp.Comparison
