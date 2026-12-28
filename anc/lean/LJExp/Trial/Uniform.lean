import LJExp.Trial.Block
import LJExp.Trial.Packing

/-! # Trial blocks with a period exponential in the inverse temperature -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low LJ.LowStatement Vibration Transport

variable {m n β κ tp α c t d : ℝ} {χ : ℝ → ℝ}

def period (α β : ℝ) := 100 * (Transport.index α β + 1)

instance (α β : ℝ) : NeZero (period α β) := by unfold period; infer_instance

lemma period_tends (ha : 0 < α) : Tendsto (period α) atTop atTop :=
  period_tendsto.comp (index_tendsto ha)

lemma period_lower (ha : 0 < α) (hb : 0 ≤ β) : Real.exp (α * β) ≤ period α β :=
  (side_range ha hb).1

private lemma small_edges (hn : 2 < n) (hm : n < m) (htp : 1 < tp)
    (hc : 0 < c) (hk : 0 < κ) (ha : 0 < α)
    (ha' : α ≤ c * (κ * ell m n tp) ^ 2 / 64 / 4) :
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Icc (1/2) tp, 8 * (period α β : ℝ) ^ 2 *
      Real.exp (-(c * (κ * ell m n t) ^ 2 / 64) * β) ≤ 1/2 := by
  have h := exp_scale ha (show 4 * α ≤ c * (κ * ell m n tp) ^ 2 / 64 by linarith)
  have hl := ell_pos hn hm (show 0 < tp by linarith)
  filter_upwards [h, eventually_ge_atTop 0] with β he hb t ht
  have h₁ := ell_lower hn hm (show 0 < t by linarith [ht.1]) ht.2
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ?_) hb)) (by positivity)) he.1
  gcongr

/-- All constants are chosen before `t` and `μ`. The period exponent may be
decreased to accommodate `Transport.physical_approximation`. -/
theorem uniform_block (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hd : 0 < d) (hd' : d ≤ 1) (hnd : 2 < n-d) :
    ∃ κ₀ η₀ D : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < D ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ᶠ β : ℝ in atTop, ∀ t ∈ Icc (1-η₀) tp, ∀ μ : ℝ,
          let M := period α β
          let ℓ := ell m n t
          ENNReal.ofReal (Real.exp (trialLog m n β μ ℓ κ (D * (M : ℝ) ^ (-d)) M)) ≤
            cI (patch (M * ℓ) (margin M)) (gW m n β μ) := by
  obtain ⟨k₁, e₁, a, _, hk₁, hk', he₁, he', ha, -, h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂, e₂, c, _, hk₂, -, he₂, -, hc, -, h₂⟩ := torus_strong hn hm hχ htp
  have hl := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨D,hD,hE⟩ := move_energy hn hm hl hd hd' hnd
  refine ⟨min k₁ k₂, min e₁ e₂, D, lt_min hk₁ hk₂, lt_min he₁ he₂,
    (min_le_left _ _).trans he', hD, ?_⟩
  intro κ hk hk₀
  obtain ⟨hk₁',hk₂'⟩ := le_min_iff.mp hk₀
  have hκ := hk₁'.trans hk'
  refine ⟨c * (κ * ell m n tp) ^ 2 / 64 / 4, by positivity, ?_⟩
  intro α hα hα'
  have hp := period_tends hα
  filter_upwards [hp.eventually h₁, hp.eventually h₂, hp.eventually (margin_tail hc),
    small_edges hn hm htp hc hk hα hα', eventually_ge_atTop 1] with β h₃ h₄ h₅ h₆ hb t ht μ
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1, ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1, ht.2⟩
  have ht' : 1/2 ≤ t := by linarith [ht₁.1]
  have hℓ := ell_lower hn hm (show 0 < t by linarith) ht.2
  have hb' := zero_lt_one.trans_le hb
  exact trial_block μ hχ hk hκ hb (hl.trans_le hℓ)
    (fun u => (mul_nonneg ha.le (gradSq_nonneg u)).trans (h₃ hk hk₁' hb' ht₁ u).1)
    hc (fun u v => (h₄ hk hk₂' hb' ht₂ u v).1) (h₆ t ⟨ht',ht.2⟩) h₅
    (hE _ hb' hℓ hk (by linarith))

end LJ.Exp.Trial
