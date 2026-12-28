import LJExp.Finite.EvenEnergy

/-!
# A common trial on discs of radius `√(1/β)`

Every assignment of distinct labels contributes. The factor `N!` cancels
the unordered normalization. Reflection of all displacements gives a lower
bound even when the reference configuration has nonzero forces.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Site Dr LZ sites HB HF)
open LowStatement (confs TorusCell torusEnergy)

variable {κ : Type} [Fintype κ] {N : ℕ} {a m n β c D E : ℝ} {Λ : Set Plane}

lemma disc_threshold (ha : 0 < a) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < β ∧ √(β⁻¹) ≤ a / 200 := by
  refine ⟨max 1 (((a / 200) ^ 2)⁻¹), le_max_left _ _, fun β hβ => ?_⟩
  have h0 := zero_lt_one.trans_le ((le_max_left _ _).trans hβ)
  exact ⟨h0, Real.sqrt_le_iff.mpr ⟨by positivity,
    (inv_le_comm₀ h0 (by positivity)).mpr ((le_max_right _ _).trans hβ)⟩⟩

lemma even_discs [DecidableEq κ] (hb : 0 < β) (hN : Fintype.card κ = N)
    (V : (κ → Plane) → ℝ) (y : κ → Plane) (hV : Measurable V)
    (hperm : ∀ σ : Equiv.Perm κ, ∀ x, V (x ∘ σ) = V x)
    (hy : ∀ i u, ‖u‖ ≤ √(β⁻¹) → y i + u ∈ Λ)
    (hsep : ∀ i j, i ≠ j → 2 * √(β⁻¹) < ‖y i - y j‖)
    (hcenter : V y - c ≤ N * E)
    (he : ∀ v : κ → Plane, (∀ i, ‖v i‖ ≤ √(β⁻¹)) →
      V (y + v) + V (y + -v) - 2 * V y ≤ N * D * √(β⁻¹) ^ 2) :
    ENNReal.ofReal (Real.exp (N * (-(Real.log β) - D / 2) - β * (N * E))) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ Λ},
        ENNReal.ofReal (Real.exp (-β * (V x - c))) := by
  let r := √(β⁻¹)
  have hr : r ^ 2 = β⁻¹ := Real.sq_sqrt (by positivity)
  let W := fun x => ENNReal.ofReal (Real.exp (-β * (V x - c)))
  have h := Low.cell_lower (Low.measurableSet_Dr r) (y := y) (Λ := Λ)
    (fun i u hu => hy i u (Low.mem_Dr.mp hu)) (fun i j hij u hu v hv he' => by
      have h1 : y i - y j = v - u := by rw [sub_eq_sub_iff_add_eq_add, he', add_comm]
      have h2 : 2 * r < ‖y i - y j‖ := hsep i j hij
      rw [h1] at h2
      linarith [norm_sub_le v u, Low.mem_Dr.mp hv, Low.mem_Dr.mp hu])
    (g := W) (fun σ x => by unfold W; rw [hperm])
  rw [hN] at h
  have h1 : (∫⁻ v in {v : κ → Plane | ∀ i, v i ∈ Dr r}, W (y + v)) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ Λ}, W x := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
      (Or.inl (by exact_mod_cast N.factorial_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact h
  let Q := (N : ℝ) * D * r ^ 2 + 2 * (N * E)
  have h2 := Low.flip_lower (Low.measurableSet_Dr r) Low.neg_Dr
    (U := fun v => V (y + v) - c) (Q := fun _ => Q)
    ((hV.comp (measurable_const_add _)).sub_const _) hb.le (fun v hv => by
      have h3 := he v (fun i => Low.mem_Dr.mp (hv i))
      unfold Q r; linarith)
  refine le_trans ?_ (h2.trans h1)
  rw [setLIntegral_const, Low.volume_pi_const, hN, Dr, Local.volume_disc (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have e : N * (-(Real.log β) - D / 2) - β * (N * E) =
      -(β / 2) * Q + N * (-Real.log β) := by unfold Q; rw [hr]; field_simp; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hb]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ _) (Real.exp_pos _).le)
  rw [Real.sq_sqrt (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

lemma frozen_lower_even (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D β₀ : ℝ, 0 ≤ D ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
    S.card * (-(Real.log β) - D) ≤ LZ Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) β := by
  obtain ⟨D, hD, h⟩ := even_frozen hn hm ha
  obtain ⟨β₀, hβ₀, ht⟩ := disc_threshold ha
  refine ⟨D / 2, β₀, by positivity, hβ₀, fun β hβ ℓ hℓ hle S hS Λ hmΛ hΛ => ?_⟩
  obtain ⟨hb, hw⟩ := ht β hβ
  have hl := ha.trans_le hℓ
  let c := HB m n ℓ S (sites ℓ S)
  have he := (frozen_ensemble hn hm hl hle hS hmΛ hΛ).1
  refine he.le_LZ hb.le ?_
  have hc : Fintype.card S = S.card := Fintype.card_coe _
  have h1 := even_discs (Λ := Λ) (c := c) (E := 0) hb hc (HB m n ℓ S) (sites ℓ S)
    (Low.measurable_HB hn hm hl S) (fun σ x => Low.HB_comp _ _ _ _ σ x)
    (fun i u hu => hΛ.1 i.1 i.2 (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, sites, add_sub_cancel_left]; linarith)))
    (fun i j hij => by
      unfold sites
      rw [← Low.triPoint_sub']
      exact lt_of_lt_of_le (by linarith : 2 * √(β⁻¹) < ℓ)
        (Low.norm_triPoint_pos hl (sub_ne_zero.mpr fun e => hij (Subtype.ext e))))
    (by unfold c; simp) (h ℓ hℓ S _ (by positivity) (by linarith))
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin S.card).symm))
    Λ (fun x : Fin S.card → Plane => ENNReal.ofReal (Real.exp (-β * (HB m n ℓ S x - c))))
  simp only [Low.HB_comp] at e
  rw [← e, mul_zero, mul_zero, sub_zero] at h1
  exact h1

lemma torus_lower_even (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D β₀ : ℝ, 0 ≤ D ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 → ∀ Λ : Set Plane, TorusCell a Γ Λ →
    Γ.index * (-(Real.log β) - D) ≤ LZ Λ (N := Γ.index)
      (torusEnergy m n a Γ) (Γ.index * Gen.latEnergy m n a) β := by
  obtain ⟨D, hD, h⟩ := even_periodic hn hm ha
  obtain ⟨β₀, hβ₀, ht⟩ := disc_threshold ha
  refine ⟨D / 2, β₀, by positivity, hβ₀, fun β hβ Γ hΓ Λ hΛ => ?_⟩
  obtain ⟨hb, hw⟩ := ht β hβ
  obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
  have hc := Low.card_reps hS
  let c := (Γ.index : ℝ) * Gen.latEnergy m n a
  have he := Low.torus_ens hn hm ha hΓ hS hΛ c
  have hΛ' : TorusCell a Γ (Low.fundD a S) := ⟨Low.measurableSet_fundD _ _, Low.fundD_unique ha S hS⟩
  refine he.le_LZ hb.le ?_
  have hc' : Fintype.card S = Γ.index := (Fintype.card_coe _).trans hc
  have h1 := even_discs (Λ := Low.fundD a S) (c := c) (E := 0) (D := D) hb hc'
    (torusEnergy m n a Γ) (sites a S) (Low.measurable_torus hn hm ha Γ)
    (fun σ x => Low.torus_comp _ σ x) (fun i u hu => Low.fundD_near ha S i.2 (by linarith))
    (fun i j hij => by
      unfold sites
      rw [← Low.triPoint_sub']
      exact lt_of_lt_of_le (by linarith : 2 * √(β⁻¹) < a)
        (Low.norm_triPoint_pos ha (sub_ne_zero.mpr fun e => hij (Subtype.ext e))))
    (by rw [Low.torus_sites hn hm ha hS]; unfold c; simp)
    (fun v hv => by
      have h2 := h Γ S hS _ (by positivity) (by linarith) v hv
      rwa [hc] at h2)
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc'.trans (Fintype.card_fin Γ.index).symm))
    (Low.fundD a S) (fun x : Fin Γ.index → Plane =>
      ENNReal.ofReal (Real.exp (-β * (torusEnergy m n a Γ x - c))))
  simp only [Low.torus_comp] at e
  rw [Low.torus_int hΛ hΛ']
  rw [← e, mul_zero, mul_zero, sub_zero] at h1
  exact h1

end LJ.Exp.Finite
