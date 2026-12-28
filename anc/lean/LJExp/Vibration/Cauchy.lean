import LJExp.Vibration.Integral

/-! # From a comparison of comparable periods to a uniform limit -/

open Set Filter Topology

namespace LJ.Exp.Vibration

noncomputable section

def side (k : ℕ) := ((100 * (k + 1) : ℕ) : ℝ)

lemma side_pos (k : ℕ) : 0 < side k := by unfold side; positivity

lemma side_mono : Monotone side := by
  intro i j hij
  unfold side; gcongr

lemma side_twice (k : ℕ) : side (2 * k + 1) = 2 * side k := by
  unfold side; push_cast; ring

def rate (k : ℕ) := side k ^ (-(1 / 3 : ℝ))

lemma rate_pos (k : ℕ) : 0 < rate k := Real.rpow_pos_of_pos (side_pos k) _

lemma rate_tendsto : Tendsto rate atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop.comp period_tendsto)

private lemma comparable {D x y a b : ℝ} (hD : 0 ≤ D) (hx : 0 < x)
    (hxy : x ≤ y) (hyx : y ≤ 2 * x)
    (h₁ : a - b ≤ D * x ^ (2 / 3 : ℝ) * (1 / x + 1 / y))
    (h₂ : b - a ≤ D * y ^ (2 / 3 : ℝ) * (1 / y + 1 / x)) :
    |a - b| ≤ 4 * D * x ^ (-(1 / 3 : ℝ)) := by
  have hy := hx.trans_le hxy
  have h₃ : y ^ (2 / 3 : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ) := by
    refine (Real.rpow_le_rpow hy.le hyx (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have h₄ := one_div_le_one_div_of_le hx hxy
  have h₅ : D * (2 * x ^ (2 / 3 : ℝ)) * (1 / x + 1 / x) =
      4 * D * x ^ (-(1 / 3 : ℝ)) := by
    rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hx.ne']
    ring
  rw [abs_le, ← h₅]
  constructor
  · rw [neg_le, neg_sub]
    exact h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hD)
      (add_le_add_left h₄ _) (by positivity) (by positivity))
  · refine h₁.trans (mul_le_mul ?_ (add_le_add_right h₄ _) (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_pos_of_pos hx (2 / 3 : ℝ)]) hD

/-- The bound on all larger periods follows by a geometric series of doublings. -/
lemma all_larger {F : ℕ → ℝ} {D : ℝ} {b : ℕ} (hD : 0 ≤ D)
    (h : ∀ i ≥ b, ∀ j ≥ b, F i - F j ≤
      D * side i ^ (2 / 3 : ℝ) * (1 / side i + 1 / side j))
    {i j : ℕ} (hi : b ≤ i) (hij : i ≤ j) :
    |F i - F j| ≤ 4 * D / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) * rate i := by
  let q := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C := 4 * D / (1 - q)
  have hC : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have eq : 4 * D + C * q = C := by
    have e : C * (1 - q) = 4 * D := div_mul_cancel₀ _ (by linarith)
    linarith
  have near (i j) (hi : b ≤ i) (hij : i ≤ j) (hj : j ≤ 2*i+1) :
      |F i - F j| ≤ 4 * D * rate i :=
    comparable hD (side_pos _) (side_mono hij) ((side_mono hj).trans_eq (side_twice _))
      (h i hi j (hi.trans hij)) (h j (hi.trans hij) i hi)
  change _ ≤ C * rate i
  suffices ∀ d : ℕ, ∀ l, b ≤ l → l ≤ j → j - l ≤ d → |F l - F j| ≤ C * rate l from
    this (j-i) i hi hij le_rfl
  intro d
  induction d with
  | zero =>
      intro l _ hl hd
      have : l = j := by omega
      rw [this, sub_self, abs_zero]; exact mul_nonneg hC (rate_pos _).le
  | succ d ih =>
      intro l hl hlj hd
      rcases le_or_gt j (2*l+1) with hj | hj
      · exact (near l j hl hlj hj).trans (mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg hC hq.le]) (rate_pos _).le)
      have h₁ := near l (2*l+1) hl (by omega) le_rfl
      have h₂ := ih (2*l+1) (by omega) hj.le (by omega)
      have h₃ : rate (2*l+1) = q * rate l := by
        rw [rate, rate, side_twice, Real.mul_rpow (by norm_num) (side_pos _).le]
      rw [h₃] at h₂
      refine (abs_sub_le (F l) (F (2*l+1)) (F j)).trans ((add_le_add h₁ h₂).trans_eq ?_)
      rw [← mul_assoc, ← add_mul, eq]

theorem limit_of_compare {X : Type} {S : Set X} {F : ℕ → X → ℝ} {D : ℝ} {b : ℕ}
    (hD : 0 ≤ D) (h : ∀ i ≥ b, ∀ j ≥ b, ∀ x ∈ S,
      F i x - F j x ≤ D * side i ^ (2 / 3 : ℝ) * (1 / side i + 1 / side j)) :
    TendstoUniformlyOn F (fun x => limUnder atTop fun i => F i x) atTop S := by
  let C := 4 * D / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))
  have he : Tendsto (fun k => C * rate k) atTop (𝓝 0) := by
    simpa only [mul_zero] using rate_tendsto.const_mul C
  have hc : UniformCauchySeqOn F atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop b).and (he.eventually (gt_mem_nhds hε)))
    refine ⟨N, ?_⟩
    intro i hi j hj x hx
    have hh (i j) (hi : N ≤ i) (hij : i ≤ j) : |F i x - F j x| < ε :=
      (all_larger (F := fun k => F k x) hD (fun k hk l hl => h k hk l hl x hx)
        (hN i hi).1 hij).trans_lt (hN i hi).2
    rw [Real.dist_eq]
    rcases le_total i j with h' | h'
    · exact hh i j hi h'
    · rw [abs_sub_comm]; exact hh j i hj h'
  refine hc.tendstoUniformlyOn_of_tendsto fun x hx => ?_
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
  rw [hl.limUnder_eq]
  exact hl

end
end LJ.Exp.Vibration
