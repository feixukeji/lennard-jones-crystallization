import LJExp.Finite.Exact.Criterion

/-! # Removing the auxiliary period from the logarithmic error

For a whole interval of periods, the error in the reference value and
the mass term together fit in half the tile budget. This works also
for the `exp (α √β)` cutoff.
-/

open Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (period H ee ee_mono)
open Vibration (rate mass)

variable {m n tp η β u J K κ B α D P F : ℝ} {p : Geometry} {χ : ℝ → ℝ}

lemma period_available (hα : 0 < α) (X : ℝ) (b : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∃ j : ℕ, b ≤ j ∧ H (period j) ≤ 4*(α*β) ∧
      ∀ u : ℝ, 1 ≤ u → u ≤ cap α β →
        X*u ≤ j+1 ∧ u ≤ j+1 ∧ rate j ≤ 1/u := by
  have h : Tendsto (fun β : ℝ => α*β) atTop atTop := tendsto_id.const_mul_atTop hα
  filter_upwards [eventually_gt_atTop 0,h.eventually_ge_atTop b,h.eventually_ge_atTop (1+Real.log 200),
    h.eventually_ge_atTop (Real.log (max 1 X))] with β hβ hb h₁ h₂
  let x := Real.exp (3*(α*β))
  let j := ⌊x⌋₊
  have hx : 1 ≤ x := Real.one_le_exp (by positivity)
  have hj : x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have he : Vibration.side j = 100*((j:ℝ)+1) := by unfold Vibration.side; push_cast; rfl
  have hl : x ≤ Vibration.side j := by rw [he]; linarith
  have hp := Vibration.side_pos j
  refine ⟨j,Nat.le_floor (le_trans (by linarith [mul_pos hα hβ] : (b:ℝ) ≤ 3*(α*β)+1)
    (Real.add_one_le_exp _)),?_,?_⟩
  · have h₃ : Vibration.side j ≤ 200*x := by
      rw [he]; linarith [show (j:ℝ) ≤ x from Nat.floor_le (zero_le_one.trans hx)]
    have h₄ := Real.log_le_log hp h₃
    rw [Real.log_mul (by norm_num) (one_pos.trans_le hx).ne',show Real.log x = _ from
      Real.log_exp (3*(α*β))] at h₄
    rw [H,← Pinned.side_eq]; linarith
  intro u hu hu'
  have hu₀ := one_pos.trans_le hu
  have h₃ : Real.log u ≤ α*β :=
    (Real.log_le_iff_le_exp hu₀).mpr (hu'.trans (Nat.floor_le (Real.exp_pos _).le))
  have h₄ : max 1 X*u ≤ j+1 := by
    refine le_trans ?_ hj
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) hu₀.ne']
    linarith [mul_pos hα hβ]
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_right _ _) hu₀.le).trans h₄,
    (le_mul_of_one_le_left hu₀.le (le_max_left _ _)).trans h₄,?_⟩
  have h₅ := (Real.le_log_iff_exp_le hp).mpr hl
  rw [rate,Real.rpow_neg hp.le,one_div u,inv_le_inv₀ (Real.rpow_pos_of_pos hp _) hu₀,
    ← Real.log_le_log_iff hu₀ (Real.rpow_pos_of_pos hp _),Real.log_rpow hp]
  linarith

lemma mass_log {j : ℕ} (hu : 1 ≤ u) (hj : u ≤ j+1) :
    mass (period j)/2 * H (period j) ≤ 50*(1/u) := by
  have hpos : 0 < (period j:ℝ) := by positivity
  have h : H (period j) ≤ period j := by
    unfold H; linarith only [Real.log_le_sub_one_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left h (half_pos (Vibration.mass_pos _)).le).trans ?_
  have he : (period j:ℝ) = 100*((j:ℝ)+1) := by unfold period; push_cast; rfl
  have hh : 100*u ≤ period j := by rw [he]; linarith
  unfold Vibration.mass
  have := one_pos.trans_le hu
  field_simp
  linarith

def torusPrice (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ σ K : ℝ) (j : ℕ)
    {N : ℕ} (f : Fiber N) (z : f.Space) :=
  f.l * Vibration.free d.m d.n χ κ d.β d.ℓ (period j) +
    σ*(Comparison.keptArea f d p z-f.l) +
    K*(Comparison.strainCost f d p + mass (period j)/2*f.l)*H (period j)

lemma period_cost {j N : ℕ} {d : Box} {f : Fiber N} {z : f.Space} {σ : ℝ}
    (hK : 0 < K) (hJ : 4*K ≤ J) (hP : 0 < P) (hF : 0 < F)
    (hβ : 0 < β) (hβ' : 2*(F+50*K)*P ≤ β) (hD : 1 ≤ D)
    (hu : 1 ≤ u) (hl : (f.l:ℝ) ≤ P*u^2) (hj : u ≤ j+1) (hj' : H (period j) ≤ 4*(α*β))
    (hv : Vibration.free d.m d.n χ κ d.β d.ℓ (period j) - fBeta d.m d.n χ κ d.β d.ℓ ≤ F*(1/u)) :
    torusPrice d p χ κ σ K j f z + D/2*(β*u^2*bn n u) ≤
      allowance d p χ κ (Real.exp (α*β)) J σ f z + D*(β*u^2*bn n u) := by
  have hu₀ := one_pos.trans_le hu
  have hh : 0 ≤ H (period j) := zero_le_one.trans (Pinned.H_one _)
  have hlog : α*β ≤ Real.log (2*Real.exp (α*β)) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hc : K*H (period j) ≤ J*Real.log (2*Real.exp (α*β)) := by
    refine le_trans (mul_le_mul_of_nonneg_left hj' hK.le) ?_
    rw [← mul_assoc,mul_comm K]
    exact mul_le_mul hJ hlog (by linarith) (by linarith)
  have hs : 0 ≤ Comparison.strainCost f d p := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  have hb : (F+50*K)*(1/u)*f.l ≤ D/2*(β*u^2*bn n u) := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (F+50*K)*(1/u))).trans ?_
    rw [show (F+50*K)*(1/u)*(P*u^2) = (2*(F+50*K)*P)/2*(u^2*(1/u)) by field_simp]
    rw [show D/2*(β*u^2*bn n u) = D*β/2*(u^2*bn n u) by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (hβ'.trans (le_mul_of_one_le_left hβ.le hD)) (by norm_num))
      (mul_le_mul_of_nonneg_left (inv_le_bn _ hu) (sq_nonneg _)) (by positivity) (by positivity)
  unfold torusPrice allowance
  linarith only [hb,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) f.l),
    mul_le_mul_of_nonneg_right (mass_log hu hj) (show 0 ≤ K*f.l by positivity),
    mul_le_mul_of_nonneg_right hc hs]

end LJ.Exp.Finite.Exact
