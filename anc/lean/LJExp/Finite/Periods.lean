import LJExp.Finite.Static
import LJExp.Finite.Tests

/-!
# Periods in the coordinates of Theorem 1.10

Convert the integer basis to a subgroup, identify the labelled energy (including
noncentral self-images), and bound the length of a shortest period. No shape
restriction is imposed on the supplied basis.
-/

open MeasureTheory Set

namespace LJ.Exp.Finite

open Low (Site)
open LowStatement (TorusCell torusEnergy pot)
open Local (perShift)

variable {b₁ b₂ : Site} {m n : ℝ} {N : ℕ}

def periods (b₁ b₂ : Site) : AddSubgroup Site :=
  (⟨⟨perShift b₁ b₂, Local.perShift_zero b₁ b₂⟩, Local.perShift_add b₁ b₂⟩ : Site →+ Site).range

lemma mem_periods {p : Site} : p ∈ periods b₁ b₂ ↔ ∃ s, perShift b₁ b₂ s = p := Iff.rfl

lemma periods_index (hd : Low.dt b₁ b₂ ≠ 0) :
    (periods b₁ b₂).index = (Low.dt b₁ b₂).natAbs := by
  refine Low.index_eq _ ?_ ?_ hd ?_
  · exact mem_periods.mpr ⟨(1, 0), by simp [perShift]⟩
  · exact mem_periods.mpr ⟨(0, 1), by simp [perShift]⟩
  · intro p hp
    obtain ⟨s, rfl⟩ := mem_periods.mp hp
    exact ⟨s.1, s.2, rfl⟩

lemma period_length {p : Site} (hp : p ∈ periods b₁ b₂) (hp' : p ≠ 0) :
    wPer m n b₁ b₂ ≤ ‖triPoint (Gen.spacing m n) p‖ := by
  obtain ⟨s, rfl⟩ := mem_periods.mp hp
  exact csInf_le ⟨0, by rintro r ⟨q, -, rfl⟩; exact norm_nonneg _⟩
    ⟨s, fun hs => hp' (by rw [hs, Local.perShift_zero]), rfl⟩

lemma wPer_bounds (ha : 0 < Gen.spacing m n) (hd : Low.dt b₁ b₂ ≠ 0) :
    Gen.spacing m n ≤ wPer m n b₁ b₂ ∧
    wPer m n b₁ b₂ ≤ Gen.spacing m n * √((Low.dt b₁ b₂).natAbs) := by
  have h₁ : Gen.spacing m n ≤ wPer m n b₁ b₂ := by
    refine le_csInf ⟨_, (1, 0), by decide, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    exact Low.norm_triPoint_pos ha fun he => hs (Local.perShift_injective hd (he.trans
      (Local.perShift_zero b₁ b₂).symm))
  refine ⟨h₁, ?_⟩
  let Γ := periods b₁ b₂
  have hi := periods_index hd
  have hi' : Γ.index ≠ 0 := by rw [hi]; omega
  obtain ⟨g, hg, h, hh, hg0, hh0, hdet, hq, hs⟩ := Low.exists_reduced Γ hi'
  have he := (Low.index_eq Γ hg hh hdet hs).symm.trans hi
  let a := Gen.spacing m n
  have h2 : ‖triPoint a g‖ * ‖triPoint a h‖ ≤ a ^ 2 * (Low.dt b₁ b₂).natAbs := by
    rw [← he]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Low.norm_sq_tri, Low.norm_sq_tri, mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have hq' : (Low.qf g : ℝ) * Low.qf h ≤ (Low.dt g h : ℝ) ^ 2 := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ a ^ 4 by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), pow_two (wPer _ _ _ _)]
  exact (mul_le_mul (period_length hg hg0) (period_length hh hh0) (ha.le.trans h₁)
    (norm_nonneg _)).trans h2

lemma independent {a : ℝ} (ha : 0 < a) (hd : Low.dt b₁ b₂ ≠ 0) :
    LinearIndependent ℝ ![triPoint a b₁, triPoint a b₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e0 : s * (b₁.1 + b₁.2 / 2) + t * (b₂.1 + b₂.2 / 2) = 0 := by
    have := congrFun (congrArg (fun z : Plane => z.ofLp) h) 0
    simp [triPoint] at this
    exact (mul_eq_zero.mp (show a * (s * (b₁.1 + b₁.2 / 2) + t * (b₂.1 + b₂.2 / 2)) = 0
      by linarith)).resolve_left ha.ne'
  have e1 : s * b₁.2 + t * b₂.2 = 0 := by
    have := congrFun (congrArg (fun z : Plane => z.ofLp) h) 1
    simp [triPoint] at this
    exact (mul_eq_zero.mp (show (a * √3 / 2) * (s * b₁.2 + t * b₂.2) = 0 by linarith)).resolve_left
      (by positivity)
  have hd' : (Low.dt b₁ b₂ : ℝ) ≠ 0 := by exact_mod_cast hd
  constructor
  · apply mul_right_cancel₀ hd'
    rw [zero_mul]; unfold Low.dt; push_cast
    linear_combination (b₂.2 : ℝ) * e0 - (b₂.1 + b₂.2 / 2 : ℝ) * e1
  · apply mul_right_cancel₀ hd'
    rw [zero_mul]; unfold Low.dt; push_cast
    linear_combination (b₁.1 + b₁.2 / 2 : ℝ) * e1 - (b₁.2 : ℝ) * e0

lemma per_cell (ha : 0 < Gen.spacing m n) (hd : Low.dt b₁ b₂ ≠ 0) :
    TorusCell (Gen.spacing m n) (periods b₁ b₂) (perDom m n b₁ b₂) := by
  let a := Gen.spacing m n
  have hm : MeasurableSet (perDom m n b₁ b₂) := by
    have e : perDom m n b₁ b₂ = (fun x => (aLJ / a) • x) ⁻¹' Local.perCell b₁ b₂ := by
      ext x
      have hinj := smul_right_injective Plane (div_pos aLJ_pos ha).ne'
      have ht : ∀ s t : ℝ, s • triPoint aLJ b₁ + t • triPoint aLJ b₂ =
          (aLJ / a) • (s • triPoint a b₁ + t • triPoint a b₂) := by
        intro s t
        rw [Gen.triPoint_resc ha, Gen.triPoint_resc ha, smul_add]
        module
      constructor
      · rintro ⟨s, t, hs, ht', rfl⟩
        exact ⟨s, t, hs, ht', (ht s t).symm⟩
      · rintro ⟨s, t, hs, ht', h⟩
        exact ⟨s, t, hs, ht', hinj (h.trans (ht s t))⟩
    rw [e]
    exact (Local.perCell_unique hd).1.preimage (measurable_const_smul _)
  refine ⟨hm, fun x => ?_⟩
  obtain ⟨s, hs, hu⟩ := Low.pgram_fund (independent ha hd) x
  refine ⟨perShift b₁ b₂ s, ⟨mem_periods.mpr ⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [perShift, Low.tri_comb]; exact hs
  rintro p ⟨hp, h⟩
  obtain ⟨t, rfl⟩ := mem_periods.mp hp
  rw [perShift, Low.tri_comb] at h
  exact congrArg (perShift b₁ b₂) (hu t h)

lemma perE_all (hn : 2 < n) (hm : n < m) (b₁ b₂ : Site) (x : Fin N → Plane) :
    perE m n b₁ b₂ x = 1 / 2 * ∑ i, ∑' q, Gen.V m n ‖x i - lift m n b₁ b₂ x q‖ := by
  unfold perE
  congr 1
  refine Finset.sum_congr rfl fun i _ =>
    tsum_subtype_eq_of_support_subset (s := {q : Fin N × Site | q ≠ (i, 0)})
      (f := fun q => Gen.V m n ‖x i - lift m n b₁ b₂ x q‖) (fun q hq h => hq ?_)
  rw [h]
  change Gen.V m n ‖x i - (x i + triPoint (Gen.spacing m n) (perShift b₁ b₂ 0))‖ = 0
  rw [Local.perShift_zero, Low.triPoint_zero', add_zero, sub_self, Low.V_zero hn hm]

lemma perE_torus (hn : 2 < n) (hm : n < m) (hd : Low.dt b₁ b₂ ≠ 0) (x : Fin N → Plane) :
    perE m n b₁ b₂ x = torusEnergy m n (Gen.spacing m n) (periods b₁ b₂) x := by
  let Γ := periods b₁ b₂
  let f := fun s : Site => (⟨perShift b₁ b₂ s, mem_periods.mpr ⟨s, rfl⟩⟩ : Γ)
  have hf : Function.Bijective f := by
    refine ⟨fun s t h => Local.perShift_injective hd (congrArg (fun q : Γ => q.1) h), fun p => ?_⟩
    obtain ⟨s, hs⟩ := mem_periods.mp p.2
    exact ⟨s, Subtype.ext hs⟩
  let e := (Equiv.refl (Fin N)).prodCongr (Equiv.ofBijective f hf)
  rw [perE_all hn hm, torusEnergy]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Low.hasSum_fin_prod (G := fun q : Fin N × Γ =>
    pot m n (x i - (x q.1 + triPoint (Gen.spacing m n) q.2.1)))
    fun j => (Low.summable_torus hn hm (Gen.spacing_pos hn hm) Γ (x i) (x j)).hasSum
  exact (e.tsum_eq _).trans h.tsum_eq

/-- The labels from `perDom` give a `PeriodicConfig` with unchanged lift. -/
lemma as_periodic (hn : 2 < n) (hm : n < m) (hN : 1 ≤ N) (hd : Low.dt b₁ b₂ ≠ 0)
    {x : Fin N → Plane} (hx : Function.Injective x) (hΛ : ∀ i, x i ∈ perDom m n b₁ b₂) :
    ∃ (B : Module.Basis (Fin 2) ℝ Plane)
      (hi : ∀ i j, x i - x j ∈ Submodule.span ℤ (range B) → i = j),
      let C : PeriodicConfig := ⟨B, N, hN, x, hi⟩
      Gen.pY C = lift m n b₁ b₂ x ∧ (N : ℝ) * Gen.perEnergy m n C = perE m n b₁ b₂ x := by
  have ha := Gen.spacing_pos hn hm
  let a := Gen.spacing m n
  let B := basisOfLinearIndependentOfCardEqFinrank (independent ha hd) (by simp)
  have hB : ⇑B = ![triPoint a b₁, triPoint a b₂] :=
    coe_basisOfLinearIndependentOfCardEqFinrank (independent ha hd) _
  have hi : ∀ i j, x i - x j ∈ Submodule.span ℤ (range B) → i = j := by
    intro i j hij
    obtain ⟨s, hs⟩ := (Gen.mem_lattice_pv
      ⟨B, 1, one_pos, fun _ => 0, fun i j _ => Subsingleton.elim i j⟩ _).mp hij
    unfold Gen.pv at hs
    change (s.1 : ℝ) • B 0 + (s.2 : ℝ) • B 1 = x i - x j at hs
    rw [hB] at hs
    have e : triPoint a (perShift b₁ b₂ s) = x i - x j := by rw [perShift, Low.tri_comb]; exact hs
    have h0 := (per_cell ha hd).rep (x j)
    have h1 := h0.unique (y₁ := perShift b₁ b₂ s) (y₂ := 0)
      ⟨mem_periods.mpr ⟨_, rfl⟩, by rw [e, add_sub_cancel]; exact hΛ i⟩
      ⟨(periods b₁ b₂).zero_mem, by rw [Low.triPoint_zero', add_zero]; exact hΛ j⟩
    rw [h1, Low.triPoint_zero'] at e
    exact hx (sub_eq_zero.mp e.symm)
  let C : PeriodicConfig := ⟨B, N, hN, x, hi⟩
  have hy : Gen.pY C = lift m n b₁ b₂ x := by
    funext q
    change x q.1 + ((q.2.1 : ℝ) • B 0 + (q.2.2 : ℝ) • B 1) = _
    rw [hB, lift, perShift, Low.tri_comb]; rfl
  have henergy : (N : ℝ) * Gen.perEnergy m n C = perE m n b₁ b₂ x := by
    rw [Gen.perEnergy_eq, perE_all hn hm]
    have h₀ : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (N : ℝ) * (2 * (C.n : ℝ))⁻¹ = 1 / 2 := by change (N : ℝ) * (2 * (N : ℝ))⁻¹ = _; field_simp
    rw [← mul_assoc, e]
    congr 1
    refine Finset.sum_congr rfl fun i _ => tsum_congr fun q => ?_
    rw [norm_sub_rev, ← hy]
    change Gen.Uz m n (Gen.pY C q - C.pts i) = Gen.V m n ‖Gen.pY C q - C.pts i‖
    by_cases h0 : Gen.pY C q - C.pts i = 0
    · rw [h0, Gen.Uz_zero, Low.V_zero hn hm]
    exact Gen.Uz_ne _ _ h0
  exact ⟨B, hi, hy, henergy⟩

/-- Deterministic hexagon estimate on the lift with the actual energy `perE`. -/
theorem torus_static (hn : 2 < n) (hm : n < m) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ b₁ b₂ : Site, Low.dt b₁ b₂ ≠ 0 →
      ∀ x : Fin N → Plane, Function.Injective x → (∀ i, x i ∈ perDom m n b₁ b₂) →
        torusHex m n τ b₁ b₂ x ≤ K * (perE m n b₁ b₂ x - N * Gen.e m n) := by
  classical
  obtain ⟨K, hK, h⟩ := static_periodic hn hm ht ht'
  refine ⟨K, hK, fun {N} hN b₁ b₂ hd x hx hΛ => ?_⟩
  have ha := Gen.spacing_pos hn hm
  obtain ⟨B, hi, hy, henergy⟩ := as_periodic hn hm hN hd hx hΛ
  let C : PeriodicConfig := ⟨B, N, hN, x, hi⟩
  rw [← henergy, ← mul_sub, torusHex, ← hy, hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine h C _ fun i hi hh => (Finset.mem_filter.mp hi).2 ?_
  refine labelled_hex ha (Gen.pY_injective C) ?_
  rw [Gen.pY, Gen.pv_zero, add_zero]
  exact hh

end LJ.Exp.Finite
