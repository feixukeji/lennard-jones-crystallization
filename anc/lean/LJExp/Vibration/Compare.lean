import LJExp.Vibration.Seam

/-! # Free energy comparison on a common period

Place `N²` independent copies of the period `M` law on the torus of side `NM`.
Compare with `M²` independent copies of the period `N` law on the same space,
charging each tiling for its own seams. Only the first law is used for expectations.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {M N : ℕ} [NeZero M] [NeZero N]
variable {m n κ β ℓ A B : ℝ} {χ : ℝ → ℝ}

private lemma log_compare {w v f : (Tor M → Plane) → ℝ} {a b : ℝ}
    (hm : Measurable w) (hw : ∀ u, 0 < w u) (hi : Integrable w) (hj : Integrable v)
    (h₁ : ∫ u, w u = 1) (h₂ : ∫ u, v u = 1) (hf : Mean (law w) f b)
    (h : ∀ u, Real.exp (a - f u) * w u ≤ v u) : a ≤ b := by
  have hit := hf.int
  rw [law, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hit
  simp only [ENNReal.toReal_ofReal (hw _).le, smul_eq_mul] at hit
  have h₃ := integral_mono ((hi.const_mul (a + 1)).sub' hit) hj (fun u => by
    dsimp only
    have h₄ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - f u)) (hw u).le).trans (h u)
    linarith only [h₄])
  rw [integral_sub (hi.const_mul _) hit, integral_const_mul, h₁, h₂, mul_one] at h₃
  have h₄ := hf.le
  rw [(law_calc hm hw hit).2] at h₄
  linarith

/-- One-sided comparison using the point second moment on the `M` torus.
The estimate is uniform when the other period grows arbitrarily fast. -/
theorem compare_free (hn : 2 < n) (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (hB : 0 ≤ B) (hM : Bounds m n χ κ β ℓ B M) {B' : ℝ} (hN : Bounds m n χ κ β ℓ B' N) :
    free m n χ κ β ℓ M - free m n χ κ β ℓ N ≤
      (32 * A * weightSum n + 5000) * B * (1 / M + 1 / N) := by
  let P := N * M
  have e : N * M = P := rfl
  have e' : M * N = P := Nat.mul_comm M N
  let ν := law (productPdf m n χ κ β ℓ e)
  have hs (i : Tor P) : Mean ν (fun u => ‖u i‖ ^ 2) B :=
    ⟨(hM.site e i).1, (hM.site e i).2⟩
  have hc := (cost_mean hn hA hB hs e).add (cost_mean hn hA hB hs e')
  let a := (P : ℝ) ^ 2 * (free m n χ κ β ℓ M - free m n χ κ β ℓ N)
  have ht := log_compare (a := a) (hM.meas e) (hM.product_pos e)
    (hM.product e).1 (hN.product e').1 (hM.product e).2 (hN.product e').2 hc (fun u => by
      rw [hM.product_eq e, hN.product_eq e', ← Real.exp_add, Real.exp_le_exp]
      have h₁ := (abs_le.mp (block_error hA hw e u)).1
      have h₂ := (abs_le.mp (block_error hA hw e' u)).2
      unfold a
      linarith only [h₁, h₂])
  have hp : 0 < (P : ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  exact ht.trans_eq (by ring)

lemma bond_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    {a : ℝ} (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ 1 / 8 → 0 < β → a ≤ ℓ →
      BondBound m n χ κ β ℓ A := by
  obtain ⟨C, hC, h⟩ := bond_error hn hm hχ ha
  have h₀ := sizeQ_nonneg hn hm a
  refine ⟨C + sizeQ m n a / 2, by positivity, ?_⟩
  intro κ β ℓ hk hk' hb hl v d
  have hu := h hk hk' hb hl v d
  have hq := abs_Q hn hm (ha.trans_le hl) v d
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le (show κ ≤ 1 by linarith))
    (mul_nonneg (wt_pos n v).le (sq_nonneg ‖d‖))
  have h₂ := mul_le_mul_of_nonneg_right (sizeQ_mono hn hm ha hl)
    (mul_nonneg (wt_pos n v).le (sq_nonneg ‖d‖))
  obtain ⟨h₃, h₄⟩ := abs_le.mp (hu.trans h₁)
  obtain ⟨h₅, h₆⟩ := abs_le.mp (hq.trans h₂)
  rw [abs_le]
  constructor <;> linarith only [h₃, h₄, h₅, h₆]

end LJ.Exp.Vibration
