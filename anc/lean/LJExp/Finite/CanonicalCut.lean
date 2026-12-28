import LJExp.Finite.Regime
import LJExp.Finite.Pairs

/-!
# Mean attraction removed by a random cut in the plane

Both estimates use the actual fixed-particle laws. A global second-moment
bound suffices for the mobile-mobile interactions. Interactions with the frozen
exterior require a further local estimate.
-/

open MeasureTheory Filter Set
open scoped Real

namespace LJ.Exp.Finite

open Low (Site HB sites Ens dcy)
open LowStatement (confs mean)

variable {N : ℕ} {m n a ℓ k β c d C D u : ℝ} {Λ : Set Plane}
  {U : (Fin N → Plane) → ℝ}

noncomputable def gridLoss (m n u : ℝ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  ∫ s in Ico (0 : ℝ) 1, pairs (attraction m n) u x s

lemma gridLoss_nonneg (m n u : ℝ) (x : Fin N → Plane) : 0 ≤ gridLoss m n u x := by
  refine integral_nonneg fun s => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (le_max_left _ _) ?_
  unfold splitCost; split <;> norm_num

lemma gridLoss_measurable (m n u : ℝ) : Measurable (gridLoss m n u (N := N)) := by
  have hg (i : Fin N) : Measurable (fun p : (Fin N → Plane) × ℝ => grid u p.2 (p.1 i)) := by
    unfold grid; fun_prop
  have hm : Measurable (Function.uncurry (fun x : Fin N → Plane => pairs (attraction m n) u x)) := by
    unfold Function.uncurry pairs
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      Measurable.mul ?_ (Measurable.ite (measurableSet_eq_fun (hg i) (hg j)) measurable_const measurable_const)
    unfold attraction
    exact measurable_const.max (((Low.measurable_V m n).comp
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_fst)).norm).neg)
  exact (hm.stronglyMeasurable.integral_prod_right
    (ν := (volume : Measure ℝ).restrict (Ico 0 1))).measurable

lemma penalty_bound (hn : 2 < n) (hm : n < m) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
        penalty m n u x ≤ C * bn n u * (Gen.energy m n x + D * N) := by
  obtain ⟨A, hA, h⟩ := penalty_mobile hn hm
  obtain ⟨c, D, hc, hD, hs⟩ := super_global hn hm
  obtain ⟨B, hB, hb⟩ := sq_le_pow (C₁ := 1) (p := 1 + m / 2) hc zero_le_one (by linarith)
  refine ⟨A, D + B, hA, by positivity, fun u hu N x hx => ?_⟩
  let T := Finset.univ.image (fun i => idx (x i))
  have hT : ∀ i, idx (x i) ∈ T := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h1 := Finset.sum_le_sum (s := T) fun r _ => hb (num x r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, one_mul,
    sum_num hT] at h1
  exact (h u hu N x T hT).trans (mul_le_mul_of_nonneg_left (by linarith [hs N x hx T hT])
    (mul_nonneg hA.le (bn_pos n hu).le))

lemma gridLoss_le_penalty (m n : ℝ) (hu : 1 ≤ u) (x : Fin N → Plane) :
    gridLoss m n u x ≤ penalty m n u x :=
  mean_pairs _ (fun _ => le_max_left _ _) (zero_lt_one.trans_le hu) x

lemma gridLoss_bound (hn : 2 < n) (hm : n < m) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
        gridLoss m n u x ≤ C * bn n u * (Gen.energy m n x + D * N) := by
  obtain ⟨C, D, hC, hD, h⟩ := penalty_bound hn hm
  exact ⟨C, D, hC, hD, fun u hu N x hx => (gridLoss_le_penalty m n hu x).trans (h u hu N x hx)⟩

lemma loss_mean (he : Ens Λ U c) (hβ : 0 < β) (hC : 0 ≤ C) (hu : 1 ≤ u)
    (hp : ∀ᵐ x ∂volume.restrict (confs Λ N), gridLoss m n u x ≤
      C * bn n u * (U x - c + D * N)) (h : mean β Λ U (fun x => U x - c) ≤ N * d) :
    canonMean β Λ U (gridLoss m n u) ≤ C * (d + D) * N * bn n u := by
  let W := fun x => Real.exp (-β * U x)
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  let M := C * bn n u
  have hM : 0 ≤ M := mul_nonneg hC (bn_pos n hu).le
  have hz : 0 < ∫ x, W x ∂μ := he.integral_pos hβ.le
  have hi := he.integrable_pow hβ 1
  simp only [pow_one] at hi
  have hj := (he.integrable_exp hβ.le).const_mul (D * N)
  have hI : ∫ x, gridLoss m n u x * W x ∂μ ≤
      ∫ x, M * ((U x - c) * W x + (D * N) * W x) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (gridLoss_nonneg _ _ _ _) (Real.exp_pos _).le)
      ((hi.add hj).const_mul M) ?_
    filter_upwards [hp] with x hx
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans (le_of_eq ?_)
    unfold M W; ring
  rw [integral_const_mul, integral_add hi hj, integral_const_mul] at hI
  change (∫ x, gridLoss m n u x * W x ∂μ) / (∫ x, W x ∂μ) ≤ _
  rw [div_le_iff₀ hz]
  change (∫ x, (U x - c) * W x ∂μ) / (∫ x, W x ∂μ) ≤ _ at h
  rw [div_le_iff₀ hz] at h
  exact hI.trans ((mul_le_mul_of_nonneg_left (add_le_add h le_rfl) hM).trans
    (le_of_eq (by unfold M; ring)))

/-- The hard-wall mobile pair cost in the large `N` regime (uniform in `ρ`). -/
theorem hard_cut (hn : 2 < n) (hm : n < m) (hk : 0 < k) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ β : ℝ, β₀ ≤ β → ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
      ∀ Λ : Set Plane, Local.HardBox ρ k N Λ → ∀ u : ℝ, 1 ≤ u →
      canonMean β Λ (N := N) (Gen.energy m n) (gridLoss m n u) ≤ C * N * bn n u := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨C, D, hC, hD, h⟩ := gridLoss_bound hn hm
  obtain ⟨A, hA, htrial⟩ := hard_trial hn hm hk
  let d := 2 * A + (k ^ 2 + 2)
  refine ⟨C * (d + (D + |Gen.e m n|)), max 1 (8 / Gen.spacing m n),
    by unfold d; positivity, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, htrial] with N hN ht β hβ ρ hρ hρ' Λ hΛ u hu
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hw : β⁻¹ ≤ Gen.spacing m n / 8 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  have he := Low.hard_ens hn hm hρ hN hΛ (N * Gen.e m n)
  refine loss_mean he hb0 hC.le hu ?_ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact (h u hu N x hx).trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left (le_abs_self (Gen.e m n)) (Nat.cast_nonneg (α := ℝ) N)])
      (mul_nonneg hC.le (bn_pos n hu).le))
  refine (excess_mean he (sq_pos_of_pos hk) (hard_area hk hρ hN hΛ) hb0
    (ht ρ hρ hρ' Λ hΛ β hb0 hw)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hs := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have h1 := (bn_antitone hn le_rfl hs).trans (bn_one _).le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (inv_le_one_of_one_le₀ hb)) hA.le
  have h3 := (thermal_bound (sq_nonneg k) hb).trans
    (mul_le_of_le_one_right (by positivity) (thermal_le_one hb))
  unfold d; linarith

lemma dcy_uniform (hn : 2 < n) (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ∀ z : Plane, ∑' p : Site, dcy n (z - triPoint ℓ p) ≤ K := by
  obtain ⟨K, hK, h⟩ := Low.exists_dcy_bound ha hn
  refine ⟨K, hK, fun ℓ hℓ z => ?_⟩
  have hl := ha.trans_le hℓ
  refine le_trans ?_ (h ((a / ℓ) • z))
  refine (Low.summable_dcy hl hn z).tsum_le_tsum (fun p => ?_) (Low.summable_dcy ha hn _)
  have he : triPoint a p = (a / ℓ) • triPoint ℓ p := by
    rw [← Low.triPoint_scale, div_mul_cancel₀ _ hl.ne']
  rw [he, ← smul_sub]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hl).mpr hℓ))

/-- Mobile energy is controlled by the frozen excess plus a linear term.
The coefficient works for every container and every `ℓ ≥ a`. -/
lemma energy_from_frozen (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, ∀ x : Fin S.card → Plane,
      Gen.energy m n x ≤ frozenCost m n ℓ S x + D * S.card := by
  obtain ⟨K, hK, h⟩ := dcy_uniform hn ha
  obtain ⟨C, hC, hv⟩ := Low.V_ge_dcy hn hm
  obtain ⟨D, hD, habs⟩ := Low.SPair.abs_V_le hn hm ha
  refine ⟨(C + 2 * D) * K, by positivity, fun ℓ hℓ S x => ?_⟩
  have hl := ha.trans_le hℓ
  let V := fun z (p : Site) => Gen.V m n ‖z - triPoint ℓ p‖
  let W := fun z (p : Site) => dcy n (z - triPoint ℓ p)
  have hout : ∀ z, ∑' p : {p : Site // p ∉ S}, W z p.1 ≤ K := by
    intro z
    unfold W
    rw [Low.tsum_notMem (Low.summable_dcy hl hn _) S]
    exact (sub_le_self _ (Finset.sum_nonneg fun _ _ => (Low.dcy_pos _ _).le)).trans (h ℓ hℓ z)
  have hin : ∀ z, ∑ p : S, W z p.1 ≤ K := by
    intro z
    rw [Finset.sum_coe_sort S (W z)]
    exact ((Low.summable_dcy hl hn z).sum_le_tsum S fun _ _ => (Low.dcy_pos _ _).le).trans (h ℓ hℓ z)
  have h1 : ∀ i : Fin S.card, -(C * K) ≤ ∑' p : {p : Site // p ∉ S}, V (x i) p.1 := by
    intro i
    refine (neg_le_neg (mul_le_mul_of_nonneg_left (hout (x i)) hC)).trans ?_
    rw [← tsum_mul_left, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun p => hv _) ((((Low.summable_dcy hl hn _).subtype _).mul_left C).neg)
      ((Low.summable_V hn hm hl _).subtype _)
  let z := sites ℓ S
  have hv' : ∀ i : S, ∀ p : Site, V (z i) p ≤ D * W (z i) p := by
    intro i p
    by_cases he : i.1 = p
    · subst p
      unfold V z sites
      rw [sub_self, Low.V_zero hn hm]
      exact mul_nonneg hD (Low.dcy_pos _ _).le
    exact (le_abs_self _).trans (habs _ (by
      unfold z sites; rw [← Low.triPoint_sub']
      exact hℓ.trans (Low.norm_triPoint_pos hl (sub_ne_zero.mpr he))))
  have h2 : ∀ i : S, ∑ j : S, V (z i) j.1 ≤ D * K := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hin (z i)) hD)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hv' i _
  have h3 : ∀ i : S, ∑' p : {p : Site // p ∉ S}, V (z i) p.1 ≤ D * K := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hout (z i)) hD)
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun p => hv' i _) ((Low.summable_V hn hm hl _).subtype _)
      (((Low.summable_dcy hl hn _).subtype _).mul_left D)
  have g1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have g2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  have g3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h3 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
    V, z, sites] at g1 g2 g3
  rw [← Low.HF_energy hn hm]
  unfold Low.HF frozenCost HB sites
  linarith only [g1, g2, g3, show 0 ≤ D * K * S.card by positivity]

theorem frozen_cut (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site, S.Nonempty →
      ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ → ∀ u : ℝ, 1 ≤ u →
      canonMean β Λ (N := S.card) (frozenE m n ℓ S) (gridLoss m n u) ≤ C * S.card * bn n u := by
  obtain ⟨A, hA, htrial⟩ := frozen_trial hn hm ha
  obtain ⟨C, D, hC, hD, h⟩ := gridLoss_bound hn hm
  obtain ⟨B, hB, he⟩ := energy_from_frozen hn hm ha
  let d := A + (π * Gen.spacing m n ^ 2 + 2)
  refine ⟨C * (d + (B + D)), max 1 (200 / a), by unfold d; positivity, le_max_left _ _,
    fun β hβ ℓ hℓ hle S hS Λ hmΛ hΛ u hu => ?_⟩
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hw : β⁻¹ ≤ a / 200 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  have hu' : frozenE m n ℓ S (N := S.card) = HB m n ℓ S := by
    funext x
    rw [frozenE, ← Low.HF_energy hn hm]; rfl
  rw [hu']
  refine loss_mean (frozen_ensemble hn hm (ha.trans_le hℓ) hle hS hmΛ hΛ).1 hb0 hC.le hu ?_ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    have hx' := he ℓ hℓ S x
    unfold frozenCost at hx'
    exact (h u hu S.card x hx).trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hC.le (bn_pos n hu).le))
  refine (htrial ℓ hℓ hle S hS Λ hmΛ hΛ β hb0 hw).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact add_le_add (mul_le_of_le_one_right hA (inv_le_one_of_one_le₀ hb))
    ((thermal_bound (by positivity) hb).trans (mul_le_of_le_one_right (by positivity) (thermal_le_one hb)))

end LJ.Exp.Finite
