import LJExp.Six.Trial

/-! # A preliminary pressure estimate, uniform in the chemical potential -/

open MeasureTheory Set Filter Topology
open scoped Real
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Low LJ.LowStatement

variable {m n β t K μ₂ : ℝ}

lemma pressure_of_trial (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hb : 0 < β)
    (h : ∀ᶠ N : ℕ in atTop,
      -(2 * N * Real.log β) - β * (N * (K / β)) ≤
        LZ (squareBox √(N / rT m n t)) (N := N) (Gen.energy m n)
          (N * Gen.latEnergy m n (ell m n t)) β) :
    β * pT m n t - β * pressure m n β (muT m n t) ≤ rT m n t * (2 * Real.log β + K) := by
  let ρ := rT m n t
  let μ := muT m n t
  have ht' : 0 < t := by linarith
  have hρ : 0 < ρ := rT_pos hn hm ht'
  have hside : Tendsto (fun N : ℕ => √((N : ℝ) / ρ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hρ)
  have h1 : ρ * (β * (μ - eT m n t) - (2 * Real.log β + K)) / β ≤
      pressure m n β μ := by
    refine ge_of_tendsto ((pressure_tendsto hn hm hb μ).comp hside) ?_
    filter_upwards [h, eventually_ge_atTop 1] with N h2 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hL : 0 < √((N : ℝ) / ρ) := Real.sqrt_pos.mpr (by positivity)
    let D := squareBox √((N : ℝ) / ρ)
    have hE := fun N => sq_ens hn hm hL N 0
    have hZ := (hE N).partition_pos hb.le
    have h3 : Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n) ≤
        grandPartition m n β μ D :=
      (grand_eq hn hm hb μ hE).1.le_tsum N fun j _ =>
        mul_nonneg (Real.exp_pos _).le ((hE j).partition_pos hb.le).le
    have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) h3
    rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h4
    unfold LZ at h2
    rw [latEnergy_ell hn hm ht', show β * (N * (K / β)) = N * K by field_simp] at h2
    have h5 : N * (β * (μ - eT m n t) - (2 * Real.log β + K)) ≤
        Real.log (grandPartition m n β μ D) := by
      unfold D ρ at *
      linarith only [h2, h4]
    simp only [Function.comp_apply]
    rw [Real.sq_sqrt (by positivity), div_le_div_iff₀ hb (by positivity)]
    calc
      _ = β * (N * (β * (μ - eT m n t) - (2 * Real.log β + K))) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h5 hb.le).trans (mul_comm _ _).le
  rw [div_le_iff₀ hb] at h1
  unfold ρ μ at h1
  unfold pT muT at *
  linarith

theorem pressure_uniform (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ t, 1 < t → muT m n t ≤ μ₂ →
      β * pT m n t + 2 - β * pressure m n β (muT m n t) ≤ C * β ^ (1/4 : ℝ) := by
  obtain ⟨l, hl, hf⟩ := spacing_floor hn hm hμ
  obtain ⟨K, hK, h⟩ := trial hn hm hl
  let M := (√3 / 2 * l ^ 2)⁻¹
  have hM : 0 < M := by unfold M; positivity
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero
  refine ⟨M * (2 + K) + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hlo.eventually (gt_mem_nhds (one_pos (α := ℝ))),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (show 0 < l/8 by positivity))]
    with β hβ hlog hw t ht hμt
  have hb : 0 < β := by linarith
  have hl' := hf t ht hμt
  have hr : rT m n t ≤ M := by
    unfold M rT
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hr' := rT_pos hn hm (show 0 < t by linarith)
  have htrial := h _ hl' _ hr' (by rw [one_div, rT, inv_inv]) β hb hw.le
  have h1 := pressure_of_trial hn hm ht hb htrial
  have h2 : Real.log β ≤ β ^ (1/4 : ℝ) := (div_le_one (by positivity)).mp hlog.le
  have h3 := Real.one_le_rpow hβ (by norm_num : (0:ℝ) ≤ 1/4)
  have h4 : 2 * Real.log β + K ≤ (2 + K) * β^(1/4:ℝ) := by nlinarith
  have h5 := mul_le_mul hr h4 (by linarith [Real.log_nonneg hβ]) hM.le
  linarith

end LJ.Exp.Six
