import LJExp.Finite.Main

/-!
# Symmetric energy differences, uniform over lattice spacings

Pairing `v` with `-v` cancels the forces, including at the surface of an
eroded hard-wall trial. All three bounds below use the same summable
majorant on the unit lattice. Its sum depends only on a lower spacing
bound and the two exponents.
-/

namespace LJ.Exp.Finite

open Low (Site dcy sites HF HB rp Reps)
open LowStatement (pot torusEnergy)

variable {m n a : ℝ}

theorem even_kernel (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ g : Site → ℝ, Summable g ∧ (∀ d, 0 ≤ g d) ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 →
    ∀ (d : Site) (z : Plane), (d = 0 → z = 0) → ‖z‖ ≤ 2 * ω →
      Gen.V m n ‖triPoint ℓ d + z‖ + Gen.V m n ‖triPoint ℓ d - z‖ -
        2 * Gen.V m n ‖triPoint ℓ d‖ ≤ ω ^ 2 * g d := by
  obtain ⟨A, hA, h1⟩ := Low.V_second hn hm ha
  obtain ⟨B, hB, h2⟩ := Low.HV_bound hn hm ha
  let C := 16 * B + A * a
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun d => C * dcy n (triPoint a d), (Low.summable_dcy_zero ha hn).mul_left C,
    fun _ => mul_nonneg hC (Low.dcy_pos _ _).le, fun ℓ hℓ ω hw hw' d z h0 hz => ?_⟩
  have hd := (Low.dcy_pos n (triPoint a d)).le
  by_cases he : d = 0
  · rw [h0 he, add_zero, sub_zero]
    linarith [show 0 ≤ ω ^ 2 * (C * dcy n (triPoint a d)) by positivity]
  have hdist := hℓ.trans (Low.norm_triPoint_pos (ha.trans_le hℓ) he)
  have hz' : ‖z‖ ≤ a / 4 := by linarith
  have h3 := (le_abs_self _).trans (Low.bf_le (h2 _ hdist) z)
  have h4 := Low.dcy_spacing (by linarith : 0 ≤ n) ha hℓ d
  have hz2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hz3 : ‖z‖ ^ 3 ≤ a * ω ^ 2 := by
    have h := mul_le_mul hz' hz2 (sq_nonneg _) (by positivity)
    linarith
  refine (h1 _ _ hdist hz').trans ?_
  have h5 := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 4 * (B * dcy n (triPoint ℓ d)) from
    mul_nonneg (by norm_num) (mul_nonneg hB (Low.dcy_pos _ _).le))
  have h6 := mul_le_mul_of_nonneg_left hz3 (mul_nonneg hA (Low.dcy_pos n (triPoint ℓ d)).le)
  have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ω ^ 2 * C by positivity)
  unfold C at h7 ⊢
  linarith only [h3, h5, h6, h7]

lemma even_free (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ (S : Finset Site) (τ : Plane),
      ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 →
      ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      let y := fun i : S => τ + triPoint ℓ i.1
      HF m n (y + v) + HF m n (y + -v) - 2 * HF m n y ≤ S.card * D * ω ^ 2 := by
  obtain ⟨g, hg, hg0, h⟩ := even_kernel hn hm ha
  let G := ∑' d, g d
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨G / 2, by positivity, fun ℓ hℓ S τ ω hw hw' v hv => ?_⟩
  intro y
  let R := fun (x : S → Plane) (i : S) => ∑ j : S, Gen.V m n ‖x i - x j‖
  have hrow : ∀ i, R (y + v) i + R (y + -v) i - 2 * R y i ≤ ω ^ 2 * G := by
    intro i
    have hb : ∑ j : S, g (i.1 - j.1) ≤ G := by
      rw [show G = ∑' p, g (i.1 - p) from (Low.tsum_site_sub g _).symm,
        Finset.sum_coe_sort S (fun j => g (i.1 - j))]
      exact ((Equiv.subLeft _).summable_iff.mpr hg).sum_le_tsum _ fun _ _ => hg0 _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg ω))
    unfold R
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have he : y i - y j = triPoint ℓ (i.1 - j.1) := by unfold y; rw [Low.triPoint_sub']; abel
    rw [show (y + v) i - (y + v) j = y i - y j + (v i - v j) by simp only [Pi.add_apply]; abel,
      show (y + -v) i - (y + -v) j = y i - y j - (v i - v j) by
        simp only [Pi.add_apply, Pi.neg_apply]; abel, he]
    exact h ℓ hℓ ω hw hw' _ _ (fun e => sub_eq_zero.mpr (congrArg v (Subtype.ext (sub_eq_zero.mp e))))
      ((norm_sub_le _ _).trans (by linarith [hv i, hv j]))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at ht
  unfold R at ht
  unfold HF
  linarith only [ht]

lemma even_frozen (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site,
      ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 →
      ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      let y := sites ℓ S
      HB m n ℓ S (y + v) + HB m n ℓ S (y + -v) - 2 * HB m n ℓ S y ≤ S.card * D * ω ^ 2 := by
  obtain ⟨g, hg, hg0, h⟩ := even_kernel hn hm ha
  obtain ⟨D, hD, hfree⟩ := even_free hn hm ha
  let G := ∑' d, g d
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨D + G, by positivity, fun ℓ hℓ S ω hw hw' v hv => ?_⟩
  intro y
  have hf := hfree ℓ hℓ S 0 ω hw hw' v hv
  simp only [zero_add] at hf
  change HF m n (y + v) + HF m n (y + -v) - 2 * HF m n y ≤ _ at hf
  let F := fun (x : S → Plane) (i : S) (p : {p : Site // p ∉ S}) =>
    Gen.V m n ‖x i - triPoint ℓ p.1‖
  let R := fun x i => ∑' p, F x i p
  have hs : ∀ x i, Summable (F x i) := fun x i =>
    (Low.summable_V hn hm (ha.trans_le hℓ) (x i)).subtype _
  have hrow : ∀ i, R (y + v) i + R (y + -v) i - 2 * R y i ≤ ω ^ 2 * G := by
    intro i
    have hgs : Summable fun q => g (i.1 - q) := (Equiv.subLeft _).summable_iff.mpr hg
    have hs' : Summable fun p : {p : Site // p ∉ S} => g (i.1 - p.1) := hgs.subtype _
    have hb : ∑' p : {p : Site // p ∉ S}, g (i.1 - p.1) ≤ G := by
      rw [Low.tsum_notMem hgs S, Low.tsum_site_sub g]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => hg0 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg ω))
    unfold R
    rw [← (hs _ _).tsum_add (hs _ _), ← tsum_mul_left, ← tsum_mul_left,
      ← ((hs _ _).add (hs _ _)).tsum_sub ((hs _ _).mul_left _)]
    refine Summable.tsum_le_tsum (fun p => ?_) (((hs _ _).add (hs _ _)).sub
      ((hs _ _).mul_left _)) (hs'.mul_left _)
    simp only [F, Pi.add_apply, Pi.neg_apply]
    have he : y i - triPoint ℓ p.1 = triPoint ℓ (i.1 - p.1) := (Low.triPoint_sub' _ _ _).symm
    rw [show y i + v i - triPoint ℓ p.1 = y i - triPoint ℓ p.1 + v i by abel,
      show y i + -v i - triPoint ℓ p.1 = y i - triPoint ℓ p.1 - v i by abel, he]
    exact h ℓ hℓ ω hw hw' _ _ (fun e => (p.2 (sub_eq_zero.mp e ▸ i.2)).elim) (by linarith [hv i])
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at ht
  unfold R F at ht
  unfold HF at hf
  unfold HB
  linarith only [hf, ht]

lemma even_periodic (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Γ : AddSubgroup Site) (S : Finset Site), Reps Γ S →
      ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 →
      ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      let y := sites a S
      torusEnergy m n a Γ (y + v) + torusEnergy m n a Γ (y + -v) -
        2 * torusEnergy m n a Γ y ≤ S.card * D * ω ^ 2 := by
  obtain ⟨g, hg, hg0, h⟩ := even_kernel hn hm ha
  let G := ∑' d, g d
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨G / 2, by positivity, fun Γ S hS ω hw hw' v hv => ?_⟩
  intro y
  let F := fun (x : S → Plane) (i : S) (p : Site) =>
    pot m n (x i - (x (rp hS p) + triPoint a (p - (rp hS p).1)))
  let R := fun x i => ∑' p, F x i p
  have hs : ∀ x i, Summable (F x i) := Low.summable_row hn hm ha hS
  have hrow : ∀ i, R (y + v) i + R (y + -v) i - 2 * R y i ≤ ω ^ 2 * G := by
    intro i
    have hgs : Summable fun q => g (i.1 - q) := (Equiv.subLeft _).summable_iff.mpr hg
    unfold R
    rw [show G = ∑' p, g (i.1 - p) from (Low.tsum_site_sub g _).symm,
      ← (hs _ _).tsum_add (hs _ _), ← tsum_mul_left, ← tsum_mul_left,
      ← ((hs _ _).add (hs _ _)).tsum_sub ((hs _ _).mul_left _)]
    refine Summable.tsum_le_tsum (fun p => ?_) (((hs _ _).add (hs _ _)).sub
      ((hs _ _).mul_left _)) (hgs.mul_left _)
    let z := v i - v (rp hS p)
    have he (w : S → Plane) : F (y + w) i p =
        Gen.V m n ‖triPoint a (i.1 - p) + (w i - w (rp hS p))‖ := by
      simp only [F, pot, y, sites, Pi.add_apply, Low.triPoint_sub']
      congr 2; abel
    have hz : F y i p = Gen.V m n ‖triPoint a (i.1 - p)‖ := by
      simpa using he 0
    rw [he, he, hz, Pi.neg_apply, Pi.neg_apply, show -v i - -v (rp hS p) = -z by unfold z; abel,
      ← sub_eq_add_neg]
    exact h a le_rfl ω hw hw' _ _ (fun e => by
      rw [← sub_eq_zero.mp e, Low.rp_mem, sub_self])
      ((norm_sub_le _ _).trans (by linarith [hv i, hv (rp hS p)]))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at ht
  rw [Low.torus_eq hn hm ha hS, Low.torus_eq hn hm ha hS, Low.torus_eq hn hm ha hS]
  unfold R F at ht
  linarith only [ht]

end LJ.Exp.Finite
