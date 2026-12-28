import LJExp.Finite.CanonicalCut

/-!
# Cost of cuts in a periodic lift

We first take an arbitrary finite list of image labels. Deep copies of this
list occur in every sufficiently large block. Divide by the number of periods
and pass to the limit before removing the restriction to the finite list.
This estimate is independent of the shape of the original basis.
-/

open MeasureTheory Filter Topology Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site)
open Gen (blk blkConf pv pY supN)

variable {m n u : ℝ}

noncomputable def penaltyTerm (m n u : ℝ) (v : Plane) :=
  attraction m n v * min 1 (2 * ‖v‖ / u)

private lemma term_nonneg (m n : ℝ) (hu : 1 ≤ u) (v : Plane) : 0 ≤ penaltyTerm m n u v := by
  have : 0 < u := by linarith
  exact mul_nonneg (le_max_left _ _) (by positivity)

private lemma copy_penalty (C : PeriodicConfig) (m n : ℝ) (hu : 1 ≤ u)
    (T : Finset (Fin C.n × Site)) :
    ∃ k : ℕ, ∀ M : ℕ, 2 * k ≤ M →
    ((M : ℝ) - 2 * k) ^ 2 * (∑ i, ∑ q ∈ T, penaltyTerm m n u (C.pts i - pY C q)) ≤
      penalty m n u (blkConf C M) := by
  let k := T.sup (fun q => supN q.2)
  refine ⟨k, fun M hM => ?_⟩
  let D : Finset Site := Finset.Ico (k : ℤ) (M - k) ×ˢ Finset.Ico (k : ℤ) (M - k)
  have hc : (D.card : ℝ) = ((M : ℝ) - 2 * k) ^ 2 := by
    have h1 : D.card = (M - 2 * k) ^ 2 := by
      have : ((M : ℤ) - k - k).toNat = M - 2 * k := by omega
      simp [D, this, pow_two]
    rw [h1]; push_cast [Nat.cast_sub hM]; ring
  let w := fun p q => penaltyTerm m n u (pY C p - pY C q)
  have h1 : penalty m n u (blkConf C M) =
      ∑ p ∈ blk C M, ∑ q ∈ blk C M, w p q := by
    let e := (blk C M).equivFin.symm
    rw [← Finset.sum_coe_sort (blk C M) (fun p => ∑ q ∈ blk C M, w p q),
      ← e.sum_comp (fun p : blk C M => ∑ q ∈ blk C M, w p.1 q)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort (blk C M) (w (e i).1),
      ← e.sum_comp (fun q : blk C M => w (e i).1 q.1)]
    rfl
  have hD : D ⊆ block M := by
    intro s hs
    simp only [D, block, Finset.mem_product, Finset.mem_Ico] at hs ⊢
    omega
  have hT : ∀ s ∈ D, T.image (Local.tr s) ⊆ blk C M := by
    intro s hs p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hd : supN q.2 ≤ k := Finset.le_sup (f := fun q => supN q.2) hq
    simp only [D, Finset.mem_product, Finset.mem_Ico] at hs
    simp only [supN, max_le_iff] at hd
    simp only [blk, block, Local.tr_apply, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  rw [h1, ← hc, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.product_subset_product (Finset.Subset.refl _) hD)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => term_nonneg _ _ hu _))
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun s hs => ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (hT s hs)
    (fun _ _ _ => term_nonneg _ _ hu _))
  rw [Finset.sum_image (Local.tr s).injective.injOn]
  refine Finset.sum_le_sum fun q _ => le_of_eq ?_
  simp only [w, pY, Local.tr_apply, Gen.pv_add, ← add_assoc, add_sub_add_right_eq_sub]

theorem periodic_penalty (hn : 2 < n) (hm : n < m) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ u : ℝ, 1 ≤ u → ∀ C : PeriodicConfig,
    ∀ T : Finset (Fin C.n × Site),
      ∑ i, ∑ q ∈ T, penaltyTerm m n u (C.pts i - pY C q) ≤
        A * bn n u * (C.n * Gen.perEnergy m n C + D * C.n) := by
  obtain ⟨A, D, hA, hD, h⟩ := penalty_bound hn hm
  refine ⟨A, D, hA, hD, fun u hu C T => ?_⟩
  obtain ⟨k, hk⟩ := copy_penalty C m n hu T
  let X := ∑ i, ∑ q ∈ T, penaltyTerm m n u (C.pts i - pY C q)
  let B := C.n * Gen.perEnergy m n C + D * C.n
  have h1 := (((tendsto_one_div_atTop_nhds_zero_nat.const_mul
    (2 * (k : ℝ))).const_sub 1).pow 2).mul_const X
  have h2 := (((Gen.bdT_tendsto C hn hm).div_const 2).const_add B).const_mul (A * bn n u)
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h4 := (hk M (by omega)).trans (h u hu _ _ (Gen.blkConf_injective C M))
    have h5 := Gen.blk_excess_le C hn hm M
    unfold Gen.excess at h5
    have hc : ((blk C M).card : ℝ) = C.n * (M : ℝ) ^ 2 := by
      rw [Gen.card_blk]; push_cast; rfl
    have h6 : Gen.energy m n (blkConf C M) + D * (blk C M).card ≤
        (M : ℝ) ^ 2 * B + Gen.bdT C m n M / 2 := by
      rw [hc] at h5 ⊢; unfold B; linarith
    have hp := h4.trans (mul_le_mul_of_nonneg_left h6 (mul_nonneg hA.le (bn_pos n hu).le))
    rw [show (1 - 2 * (k : ℝ) * (1 / M)) ^ 2 * X =
      ((M : ℝ) - 2 * k) ^ 2 * X / M ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    exact hp.trans (le_of_eq (by field_simp)))
  simpa [X, B] using h3

/-- The full weighted interaction on the lift. No restriction on image
distance or on the aspect ratio of the fundamental domain is necessary. -/
theorem periodic_images (hn : 2 < n) (hm : n < m) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ u : ℝ, 1 ≤ u → ∀ C : PeriodicConfig,
      let f := fun p : Fin C.n × (Fin C.n × Site) =>
        penaltyTerm m n u (C.pts p.1 - pY C p.2)
      Summable f ∧ ∑' p, f p ≤ A * bn n u * (C.n * Gen.perEnergy m n C + D * C.n) := by
  obtain ⟨A, D, hA, hD, h⟩ := periodic_penalty hn hm
  refine ⟨A, D, hA, hD, fun u hu C => ?_⟩
  let f := fun p : Fin C.n × (Fin C.n × Site) =>
    penaltyTerm m n u (C.pts p.1 - pY C p.2)
  have hf : ∀ p, 0 ≤ f p := fun _ => term_nonneg m n hu _
  have hb (T : Finset (Fin C.n × (Fin C.n × Site))) :
      ∑ p ∈ T, f p ≤ A * bn n u * (C.n * Gen.perEnergy m n C + D * C.n) := by
    have hT : T ⊆ Finset.univ ×ˢ T.image Prod.snd := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun p _ _ => hf p).trans ?_
    rw [Finset.sum_product]
    exact h u hu C _
  have hs := summable_of_sum_le hf hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- In particular the central copy, regardless of the chosen representatives. -/
theorem periodic_cut (hn : 2 < n) (hm : n < m) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (b₁.1 * b₂.2 - b₁.2 * b₂.1).natAbs = N →
    ∀ u : ℝ, 1 ≤ u →
      canonMean β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂)
        (gridLoss m n u) ≤ C * N * bn n u := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨A, D, hA, hD, h⟩ := periodic_penalty hn hm
  obtain ⟨K, hK, htrial⟩ := periodic_trial hn hm ha
  let d := K + (π * a ^ 2 + 2)
  refine ⟨A * (d + (D + |Gen.e m n|)), max 1 (8 / a), by unfold d; positivity, le_max_left _ _,
    fun β hβ N hN b₁ b₂ hdet u hu => ?_⟩
  have hd : Low.dt b₁ b₂ ≠ 0 := by unfold Low.dt; omega
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd).trans hdet
  have hΓ : Γ.index ≠ 0 := by omega
  clear hdet
  subst N
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hw : β⁻¹ ≤ a / 8 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  have hΛ := per_cell ha hd
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have he := Low.torus_ens hn hm ha hΓ hS hΛ (Γ.index * Gen.e m n)
  have hU : (perE m n b₁ b₂ (N := Γ.index)) = LowStatement.torusEnergy m n a Γ :=
    funext (perE_torus hn hm hd)
  rw [hU]
  refine loss_mean he hb0 hA.le hu ?_ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, ae_restrict_mem he.measBox] with x hx hxΛ
    obtain ⟨B, hi, hy, henergy⟩ := as_periodic hn hm hN hd hx hxΛ
    let C : PeriodicConfig := ⟨B, Γ.index, hN, x, hi⟩
    have h1 := h u hu C (Finset.univ.image fun j => (j, 0))
    have hj : Function.Injective (fun j : Fin C.n => (j, (0 : Site))) :=
      fun i j e => congrArg Prod.fst e
    have h2 (j : Fin C.n) : pY C (j, 0) = C.pts j := by rw [pY, Gen.pv_zero, add_zero]
    simp only [Finset.sum_image hj.injOn, h2] at h1
    refine (gridLoss_le_penalty m n hu x).trans (h1.trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA.le (bn_pos n hu).le)))
    change Γ.index * Gen.perEnergy m n C + D * Γ.index ≤ _
    rw [henergy, hU]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Gen.e m n)) (Nat.cast_nonneg (α := ℝ) Γ.index)]
  refine (htrial Γ hΓ _ hΛ β hb0 hw).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact add_le_add (mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ hb))
    ((thermal_bound (by positivity) hb).trans (mul_le_of_le_one_right (by positivity) (thermal_le_one hb)))

end LJ.Exp.Finite
