import LJExp.Finite.Exterior

/-!
# Energy of small displacements

The same summable majorant works for all lattice spacings bounded below.
The perturbation can include a small relative compression.
-/

namespace LJ.Exp.Finite

open Low (Site HF)

variable {m n a : ℝ}

lemma power_relative {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s δ : ℝ, 0 < r → |s - r| ≤ δ * r → δ ≤ 3 / 4 →
      |s ^ (-p) - r ^ (-p)| ≤ C * δ * r ^ (-p) := by
  let C := p * (1 / 4 : ℝ) ^ (-p - 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have h : ∀ y : ℝ, |y| ≤ 3 / 4 → |(1 + y) ^ (-p) - 1| ≤ C * |y| := by
    intro y hy
    have hb := Low.step_bound (g := fun x => (1 + x) ^ (-p) - 1)
      (g1 := fun x => -p * (1 + x) ^ (-p - 1)) (k := 0) (r := 3 / 4) (fun x hx => by
        have ht : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
        have h0 : 1 + x ≠ 0 := by linarith [(abs_le.mp hx).1]
        simpa using (ht.rpow_const (p := -p) (Or.inl h0)).sub_const 1)
      (by simp) hC (fun x hx => by
        have ht : 1 / 4 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
        rw [pow_zero, mul_one, abs_mul, abs_neg, abs_of_pos hp,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
          ht (by linarith)) hp.le) hy
    simpa using hb
  refine ⟨C, hC, fun r s δ hr hs hδ => ?_⟩
  let y := (s - r) / r
  have hy : |y| ≤ δ := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hs
  have hy0 : 0 ≤ 1 + y := by linarith [(abs_le.mp hy).1]
  have e : s = (1 + y) * r := by unfold y; field_simp; ring
  conv_lhs => rw [e, Real.mul_rpow hy0 hr.le, ← sub_one_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  exact mul_le_mul_of_nonneg_right ((h y (hy.trans hδ)).trans
    (mul_le_mul_of_nonneg_left hy hC)) (Real.rpow_nonneg hr.le _)

private lemma power_kernel {p : ℝ} (hp : 2 < p) (ha : 0 < a) :
    ∃ g : Site → ℝ, Summable g ∧ (∀ d, 0 ≤ g d) ∧
      ∀ ℓ : ℝ, a ≤ ℓ → ∀ d : Site, d ≠ 0 → ∀ s δ : ℝ,
        |s - ‖triPoint ℓ d‖| ≤ δ * ‖triPoint ℓ d‖ → δ ≤ 3 / 4 →
        |s ^ (-p) - ‖triPoint ℓ d‖ ^ (-p)| ≤ δ * g d := by
  obtain ⟨C, hC, h⟩ := power_relative (show 0 < p by linarith)
  refine ⟨fun d => C * a ^ (-p) * ‖triPoint 1 d‖ ^ (-p),
    Low.summable_of_nz ((Gen.summable_Z hp).mul_left _), fun _ => by positivity,
    fun ℓ hℓ d hd s δ hs hδ => ?_⟩
  have hl := ha.trans_le hℓ
  have h0 := hl.trans_le (Low.norm_triPoint_pos hl hd)
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) h0
  refine (h _ _ _ h0 hs hδ).trans ?_
  rw [Gen.triPoint_one_norm ℓ hl, Real.mul_rpow hl.le (norm_nonneg _)]
  have he := Real.rpow_le_rpow_of_nonpos ha hℓ (show -p ≤ 0 by linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (norm_nonneg (triPoint 1 d)) _)) (mul_nonneg hC hδ0)).trans (le_of_eq (by ring))

theorem bond_kernel (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ g : Site → ℝ, Summable g ∧ (∀ d, 0 ≤ g d) ∧
      ∀ ℓ : ℝ, a ≤ ℓ → ∀ d : Site, d ≠ 0 → ∀ s δ : ℝ,
        |s - ‖triPoint ℓ d‖| ≤ δ * ‖triPoint ℓ d‖ → δ ≤ 3 / 4 →
        Gen.V m n s ≤ Gen.V m n ‖triPoint ℓ d‖ + δ * g d := by
  obtain ⟨f, hf, hf0, h1⟩ := power_kernel (hn.trans hm) ha
  obtain ⟨g, hg, hg0, h2⟩ := power_kernel hn ha
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 := hn0.trans hm
  refine ⟨fun d => (n * f d + m * g d) / (m - n), ((hf.mul_left n).add (hg.mul_left m)).div_const _,
    fun d => by have := hf0 d; have := hg0 d; positivity, fun ℓ hℓ d hd s δ hs hδ => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (h1 ℓ hℓ d hd s δ hs hδ)).2 hn0.le
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (h2 ℓ hℓ d hd s δ hs hδ)).1 hm0.le
  rw [Gen.V, Gen.V, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hmn]
  linarith

lemma perturbed_dist {t ω : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hw : 0 ≤ ω)
    {d : Site} (hd : d ≠ 0) {z : Plane} (hz : ‖z‖ ≤ 2 * ω) :
    |‖triPoint (a * (1 - t)) d + z‖ - ‖triPoint a d‖| ≤
      (t + 2 * ω / a) * ‖triPoint a d‖ := by
  let v := triPoint a d
  have h1 : triPoint (a * (1 - t)) d = (1 - t) • v := by
    rw [mul_comm, Low.triPoint_scale]
  rw [h1]
  have h2 := abs_norm_sub_norm_le ((1 - t) • v + z) v
  rw [show (1 - t) • v + z - v = z - t • v by module] at h2
  refine h2.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg ht, add_mul]
  have h3 := mul_le_mul_of_nonneg_left (Low.norm_triPoint_pos ha hd) (show 0 ≤ 2 * ω / a by positivity)
  rw [div_mul_cancel₀ _ ha.ne'] at h3
  change ‖z‖ + t * ‖v‖ ≤ t * ‖v‖ + 2 * ω / a * ‖v‖
  exact (add_comm _ _).le.trans (add_le_add le_rfl (hz.trans h3))

theorem free_perturb (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset Site) (τ : Plane) (t ω : ℝ),
    0 ≤ t → t ≤ 1 / 2 → 0 ≤ ω → ω ≤ a / 8 →
    ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      HF m n (fun i : S => τ + triPoint (a * (1 - t)) i.1 + v i) ≤
      HF m n (fun i : S => τ + triPoint a i.1) + K * S.card * (t + 2 * ω / a) := by
  obtain ⟨g, hg, hg0, h⟩ := bond_kernel hn hm ha
  refine ⟨1 / 2 * ∑' d, g d, mul_nonneg (by norm_num) (tsum_nonneg hg0),
    fun S τ t ω ht ht' hw hw' v hv => ?_⟩
  let δ := t + 2 * ω / a
  have hδ : δ ≤ 3 / 4 := by
    have : 2 * ω / a ≤ 1 / 4 := (div_le_iff₀ ha).mpr (by linarith)
    unfold δ; linarith
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  let x := fun i : S => τ + triPoint a i.1
  let y := fun i : S => τ + triPoint (a * (1 - t)) i.1 + v i
  have pair : ∀ i j : S, Gen.V m n ‖y i - y j‖ ≤
      Gen.V m n ‖x i - x j‖ + δ * g (i.1 - j.1) := by
    intro i j
    by_cases hij : i = j
    · rw [hij, sub_self, sub_self]
      exact le_add_of_nonneg_right (mul_nonneg hδ0 (hg0 _))
    have hd : i.1 - j.1 ≠ 0 := sub_ne_zero.mpr fun e => hij (Subtype.ext e)
    have hz : ‖v i - v j‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith [hv i, hv j])
    have he : y i - y j = triPoint (a * (1 - t)) (i.1 - j.1) + (v i - v j) := by
      rw [Low.triPoint_sub']; unfold y; abel
    rw [he, show x i - x j = triPoint a (i.1 - j.1) by
      rw [Low.triPoint_sub']; unfold x; abel]
    exact h a le_rfl _ hd _ δ (perturbed_dist ha ht hw hd hz) hδ
  have row : ∀ i : S, ∑ j : S, Gen.V m n ‖y i - y j‖ ≤
      (∑ j : S, Gen.V m n ‖x i - x j‖) + δ * ∑' d, g d := by
    intro i
    refine (Finset.sum_le_sum (fun j _ => pair i j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hδ0)
    rw [← Low.tsum_site_sub g i.1, Finset.sum_coe_sort S fun j => g (i.1 - j)]
    exact ((Equiv.subLeft i.1).summable_iff.mpr hg).sum_le_tsum S fun j _ => hg0 _
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
  change HF m n y ≤ HF m n x + _ * δ
  unfold HF
  linarith

end LJ.Exp.Finite
