import LJExp.Maximal
import LJExp.Tempered
import LJLow.StatementGibbs

/-!
# From the DLR equations to temperedness

The square averages of the squared counts are almost surely bounded, by
the maximal inequality and translation invariance. The exterior sums are
absolutely convergent before the change of Gibbs specifications.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LJ.Exp
open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

theorem gibbsTempered (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : IsGibbs m n β μ P) : ∀ᵐ S ∂P, Tempered S := by
  have := hP.prob
  have hs := gibbsStationary m n β μ hn hm hb P hP
  obtain ⟨C, -, h⟩ := exp_sq hn hm hb μ (κ := 1) zero_le_one
  refine Maximal.tempered_of_inv (fun r => hs.shift _) (M := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top fun r => le_trans ?_ (h P hP r)
  refine lintegral_mono_ae ?_
  filter_upwards [Tf_ne_top hn hm hP r] with S hS
  refine (pow_le_pow_left' (cnt_le_Tf n S r) 2).trans ?_
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, one_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ((Tf n S r).toReal ^ 2)])

theorem toLowGibbs (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : IsGibbs m n β μ P) :
    LowStatement.GibbsState m n β μ P := by
  refine ⟨hP.prob, gibbsTempered hn hm hb hP, ?_⟩
  intro z s hs f hf
  rw [hP.dlr z s hs f hf]
  refine lintegral_congr_ae ?_
  filter_upwards [Tf_ne_top hn hm hP 0] with S hS
  let ξ := S.out (Local.square z s)
  have hout : Tf n ξ 0 ≠ ⊤ := ne_top_of_le_ne_top hS (Tf_out_square_le n S z s 0)
  have hW : ∀ {N : ℕ} (x : Fin N → Plane),
      gWeight m n β μ ξ x = LowStatement.boltz m n β μ ξ x := by
    intro N x
    unfold gWeight
    rw [ite_eq_left (fun i => (summable_iff hn hm ξ (x i)).mpr
      (nb_ne_top_of_Tf (by linarith) hout (x i)))]
    rfl
  unfold partG LowStatement.partOut
  simp only [ξ] at hW
  simp only [hW]

theorem toLocalGibbs (hb : 0 < β) (hP : IsGibbs 12 6 β μ P) :
    Local.IsGibbs β μ P := by
  have h := toLowGibbs (by norm_num) (by norm_num) hb hP
  refine ⟨h.prob, h.tempered, ?_⟩
  intro z s hs f hf
  rw [h.dlr z s hs f hf]
  unfold LowStatement.partOut Local.partG LowStatement.boltz Local.gWeight
    LowStatement.outerV Local.outer Gen.energy LJ.energy
  simp only [V_twelve_six dist_nonneg]

/-- Theorem 1.7 with the Gibbs hypothesis of Theorem 1.8. -/
def GibbsStatesDLR : Prop :=
  ∀ β μ : ℝ, 1e12 ≤ β → ∀ P : Measure Config, IsGibbs 12 6 β μ P →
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

theorem gibbsStatesDLR : GibbsStatesDLR := by
  intro β μ hb P hP
  exact gibbsStatesAll β μ hb P (toLocalGibbs (by linarith) hP)

end LJ.Exp
