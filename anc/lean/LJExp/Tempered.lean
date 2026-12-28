import LJExp.Trans
import LJLocal.Gibbs

/-!
# Theorem 1.7 without the hypothesis of translation invariance

Tempered Gibbs states of the `(12, 6)` potential in the sense of `LJLocal/StatementGibbs.lean` are
Gibbs states in the sense of `LJExp/Defs.lean`, so they are translation invariant by
`gibbsStationary`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

/-- Theorem 1.7 for all tempered Gibbs states of the `(12, 6)` potential: `LJ.Local.GibbsStates`
without the hypothesis `Stationary P`, and with translation invariance as a conclusion. -/
def GibbsStatesAll : Prop :=
  ∀ β μ : ℝ, 1e12 ≤ β → ∀ P : Measure Config, Local.IsGibbs β μ P →
    Stationary P ∧
    (μ < eTri → density P ≤ ENNReal.ofReal (Real.exp (-β * (eTri - μ) / 2))) ∧
    ∀ t : ℝ, 1 ≤ t → t ≤ 2 → μ = Local.muT t →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
        (Measurable fun S : Config => S.meas {x | x ∈ Local.square 0 1 ∧ Local.DefectAt t R ε S x}) ∧
        Local.defectDensity P t R ε ≤
          ENNReal.ofReal (2 * Creg R ε * (1 / β) * (rhoT t * Real.log β + 52))) ∧
      (eTri + 40 * (1 / β) * Real.log β ≤ μ →
        ENNReal.ofReal (rhoT 1 / 2) ≤ density P ∧
        ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
          Local.defectDensity P t R ε / density P ≤ ENNReal.ofReal (430 * Creg R ε * (1 / β)))

lemma cnt_le_sq (S : Config) (r : ℤ × ℤ) : cnt S r ≤ cnt S r ^ 2 := by
  have h : cnt S r = 0 ∨ 1 ≤ cnt S r := by
    rcases eq_or_ne (cnt S r) 0 with h0 | h0
    · exact Or.inl h0
    · right
      obtain ⟨y, hy⟩ : (cell r ∩ S.1).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        refine h0 ?_
        rw [cnt, S.meas_apply (measurableSet_cell r), he, measure_empty]
      rw [cnt, S.meas_apply (measurableSet_cell r), ← Measure.count_singleton y]
      exact measure_mono (singleton_subset_iff.mpr hy)
  rcases h with h | h
  · rw [h]; simp
  · rw [pow_two]; exact le_mul_of_one_le_left zero_le h

/-- The larger coordinate. -/
def rad (r : ℤ × ℤ) : ℕ := max r.1.natAbs r.2.natAbs

lemma mem_boxR_rad (r : ℤ × ℤ) : r ∈ boxR (rad r) := by
  rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, rad]
  omega

lemma rad_le_norm (r : ℤ × ℤ) : (rad r : ℝ) ≤ ‖intPt r‖ := by
  have h0 : |(r.1 : ℝ)| ≤ ‖intPt r‖ := by simpa [intPt] using abs_coord_le (intPt r) 0
  have h1 : |(r.2 : ℝ)| ≤ ‖intPt r‖ := by simpa [intPt] using abs_coord_le (intPt r) 1
  rw [rad, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  exact max_le h0 h1

/-- Tempered configurations have finite weighted counts. -/
lemma Tf_ne_top_of_tempered {n : ℝ} (hn : 5 ≤ n) {S : Config} (h : Tempered S) : Tf n S 0 ≠ ⊤ := by
  classical
  obtain ⟨C, hC⟩ := h
  have h1 : ∀ l : ℕ, ∑ r ∈ boxR l, cnt S r ≤ C * (2 * l + 1) ^ 2 := fun l =>
    (Finset.sum_le_sum fun r _ => cnt_le_sq S r).trans (hC l)
  have h2 : ∀ r, kw n (0 - r) * cnt S r ≤ ∑' l : ℕ, if r ∈ boxR l then
      ENNReal.ofReal ((1 + (l : ℝ)) ^ (-n)) * cnt S r else 0 := by
    intro r
    refine le_trans ?_ (ENNReal.le_tsum (rad r))
    rw [if_pos (mem_boxR_rad r), kw_comm, sub_zero]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    unfold kd
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [rad_le_norm r]) (by linarith)
  have h3 : ∀ l : ℕ, (∑' r, if r ∈ boxR l then ENNReal.ofReal ((1 + (l : ℝ)) ^ (-n)) * cnt S r
      else 0) ≤ C * ENNReal.ofReal (4 * (1 + (l : ℝ)) ^ (2 - n)) := by
    intro l
    rw [tsum_eq_sum (s := boxR l) fun r hr => if_neg hr, Finset.sum_congr rfl fun r hr => if_pos hr,
      ← Finset.mul_sum]
    refine (mul_le_mul_right (h1 l) _).trans ?_
    have e : (2 * (l : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal ((2 * (l : ℝ) + 1) ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      norm_num
    rw [e, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have hl : (0 : ℝ) < 1 + l := by positivity
    have e2 : (1 + (l : ℝ)) ^ (2 - n) = (1 + (l : ℝ)) ^ (-n) * (1 + (l : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (1 + (l : ℝ)) 2, ← Real.rpow_add hl]
      congr 1; push_cast; ring
    rw [e2]
    have h4 : (2 * (l : ℝ) + 1) ^ 2 ≤ 4 * (1 + l) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hl.le (-n))
    linarith
  have h5 : Tf n S 0 ≤ C * ∑' l : ℕ, ENNReal.ofReal (4 * (1 + (l : ℝ)) ^ (2 - n)) := by
    unfold Tf
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h3
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C) ?_) h5
  refine Summable.tsum_ofReal_ne_top (Summable.mul_left _ ?_)
  have h6 : Summable fun l : ℕ => ((l : ℝ)) ^ (2 - n) := Real.summable_nat_rpow.mpr (by linarith)
  refine ((summable_nat_add_iff 1).mpr h6).congr fun l => ?_
  push_cast; rw [add_comm]

lemma Tf_out_square_le (n : ℝ) (S : Config) (z : Plane) (s : ℝ) (i : ℤ × ℤ) :
    Tf n (S.out (Local.square z s)) i ≤ Tf n S i := by
  refine ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _
  unfold cnt
  rw [S.meas_out (measurableSet_square z s)]
  exact Measure.restrict_apply_le _ _

lemma nb_ne_top_of_Tf {n : ℝ} (hn : 0 ≤ n) {S : Config} (hS : Tf n S 0 ≠ ⊤) (a : Plane) :
    nb n S a ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS))
    ((nb_le_Tf hn S (mem_cell_idx a)).trans (mul_le_mul_right (Tf_le_Tf_zero hn S _) _))

lemma V_twelve_six {r : ℝ} (hr : 0 ≤ r) : Gen.V 12 6 r = V r := by
  unfold Gen.V V
  rw [Real.rpow_neg hr, Real.rpow_neg hr, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  push_cast; ring

lemma gWeight_twelve_six (β μ : ℝ) {ξ : Config} (hξ : ∀ a, nb 6 ξ a ≠ ⊤) {N : ℕ}
    (x : Fin N → Plane) : gWeight 12 6 β μ ξ x = Local.gWeight β μ ξ x := by
  unfold gWeight
  rw [if_pos fun i => (summable_iff (by norm_num) (by norm_num) ξ (x i)).mpr (hξ (x i))]
  unfold Local.gWeight Local.outer Gen.energy LJ.energy
  simp only [V_twelve_six dist_nonneg]

/-- The two definitions of a Gibbs state agree for tempered states. -/
theorem isGibbs_of_tempered {β μ : ℝ} {P : Measure Config} (hP : Local.IsGibbs β μ P) :
    IsGibbs 12 6 β μ P := by
  have hprob := hP.prob
  have hT : ∀ᵐ S ∂P, ∀ (z : Plane) (s : ℝ) (a : Plane), nb 6 (S.out (Local.square z s)) a ≠ ⊤ := by
    filter_upwards [hP.tempered] with S hS z s a
    exact nb_ne_top_of_Tf (by norm_num) (ne_top_of_le_ne_top (Tf_ne_top_of_tempered (by norm_num) hS)
      (Tf_out_square_le 6 S z s 0)) a
  have hZ : ∀ (z : Plane) (s : ℝ), ∀ᵐ S ∂P, partG 12 6 β μ (Local.square z s)
      (S.out (Local.square z s)) = Local.partG β μ (Local.square z s) (S.out (Local.square z s)) := by
    intro z s
    filter_upwards [hT] with S hS
    unfold partG Local.partG
    simp only [gWeight_twelve_six β μ (hS z s)]
  refine ⟨hprob, fun z s hs => ?_, fun z s hs f hf => ?_⟩
  · -- the equation for the constant function one
    have h1 := hP.dlr z s hs (fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at h1
    have h2 : (fun S : Config => (Local.partG β μ (Local.square z s) (S.out (Local.square z s)))⁻¹ *
        Local.partG β μ (Local.square z s) (S.out (Local.square z s))) =ᵐ[P] fun _ => 1 := by
      refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun S => ENNReal.inv_mul_le_one _) ?_
        aemeasurable_const ?_
      · exact ne_of_eq_of_ne h1.symm ENNReal.one_ne_top
      · simp only [lintegral_const, measure_univ, mul_one]; exact h1.le
    filter_upwards [h2, hZ z s] with S hS hSZ htop
    rw [← hSZ, htop] at hS
    simp at hS
  · rw [hP.dlr z s hs f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hT, hZ z s] with S hS hSZ
    simp only [hSZ, gWeight_twelve_six β μ (hS z s)]

/-- Tempered Gibbs states of the `(12, 6)` potential are translation invariant. -/
theorem stationary_of_tempered {β μ : ℝ} (hβ : 0 < β) {P : Measure Config}
    (hP : Local.IsGibbs β μ P) : Stationary P :=
  gibbsStationary 12 6 β μ (by norm_num) (by norm_num) hβ P (isGibbs_of_tempered hP)

/-- Theorem 1.7 for all tempered Gibbs states. -/
theorem gibbsStatesAll : GibbsStatesAll := by
  intro β μ hβ P hP
  have hS := stationary_of_tempered (by linarith) hP
  exact ⟨hS, gibbsStates β μ hβ P hP hS⟩

end LJ.Exp
