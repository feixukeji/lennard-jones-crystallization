import LJLocal.CanonC2Num
import LJLocal.CanonLower
import LJLocal.CanonAbs
import LJLocal.VolFlat
import LJLocal.VolPer
import LJLocal.TorusGibbs

/-!
# Lemma 9.3 for free, frozen and periodic boundary conditions

`∫ e^{-βΦ} ≥ N! (π / (e C β))^N e^{-βΦ(c)}` for every `C ≥ C₂(ℓ)` with `C β ≥ 10¹²`, `c` a set of
`N` points of `ℓ A₂`.
-/

open MeasureTheory
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

/-- `partition_ge` with the radius `r² = 1/(Cβ)`. -/
theorem partition_ge_opt {Φ : (Fin N → Plane) → ℝ} (hΦ : Measurable Φ)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, Φ (fun k => x (σ k)) = Φ x) (c : Fin N → Plane)
    (hsep : ∀ i j, i ≠ j → 0.88 ≤ ‖c i - c j‖) {A : Fin N → Fin N → ℝ}
    {B : Fin N → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i, 0 ≤ B i) {C : ℝ}
    (hC0 : 0 < C) (hC : ∀ i, ∑ j ∈ Finset.univ.erase i, A i j + B i ≤ 4 * C)
    (h2 : ∀ u : Fin N → Plane, (∀ i, ‖u i‖ ≤ 1e-6) →
      Φ (c + u) + Φ (c - u) ≤ 2 * Φ c + quadF A B u)
    {Λ : Set Plane} (hΛ : ∀ i, Metric.closedBall (c i) 1e-6 ⊆ Λ) {β : ℝ} (hβ : 0 < β)
    (hCβ : 1e12 ≤ C * β) :
    ENNReal.ofReal ((N.factorial : ℝ) * (π / (Real.exp 1 * C * β)) ^ N *
        Real.exp (-β * Φ c)) ≤
      partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) Φ β := by
  have hCβ0 : 0 < C * β := mul_pos hC0 hβ
  set r : ℝ := √((C * β)⁻¹) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr hCβ0)
  have hr2 : r ^ 2 = (C * β)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hCβ0.le)
  have hr1 : r ≤ 1e-6 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hr2]
    refine (inv_anti₀ (by norm_num) hCβ).trans (by norm_num)
  have h := partition_ge hΦ hperm c hr0 (fun i j hij => by
      have := hsep i j hij
      norm_num at this hr1 ⊢; linarith) hA hB hC0.le hC
    (fun u hu => h2 u fun i => by
      have := hu i (Set.mem_univ _)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans hr1)
    (fun i => (Metric.closedBall_subset_closedBall hr1).trans (hΛ i)) hβ.le
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h
  have e1 : -β * (Φ c + C * N * r ^ 2) = -β * Φ c + N * (-1) := by
    rw [hr2]; field_simp; ring
  have e2 : π / (Real.exp 1 * C * β) = π * (C * β)⁻¹ * Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.exp_pos 1
    field_simp
  rw [e1, Real.exp_add, Real.exp_nat_mul, hr2, e2, mul_pow (π * (C * β)⁻¹)]
  ring

/-! ### The lattice sum of `M₂` -/

/-- `M₂` of the pair of sites `p`, `q`. -/
noncomputable def cst (ℓ : ℝ) (p q : ℤ × ℤ) : ℝ :=
  if q = p then 0 else M2 ‖triPoint ℓ p - triPoint ℓ q‖

lemma cst_nonneg (ℓ : ℝ) (p q : ℤ × ℤ) : 0 ≤ cst ℓ p q := by
  unfold cst; split
  · exact le_rfl
  · exact M2_nonneg _

lemma cst_sum {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) (p : ℤ × ℤ) :
    Summable (cst ℓ p) ∧ ∑' q, cst ℓ p q = 4 * C2 ℓ := by
  set G : ℤ × ℤ → ℝ := fun v => if v = 0 then 0 else M2 ‖triPoint ℓ v‖ with hG
  have e1 : ∀ q, cst ℓ p q = G (Equiv.subLeft p q) := by
    intro q
    simp only [cst, hG, Equiv.subLeft_apply, sub_eq_zero, triPoint_sub]
    by_cases h : q = p
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun e => h e.symm]
  have hinj : Function.Injective (Subtype.val : NZ → ℤ × ℤ) := Subtype.val_injective
  have hsupp : Function.support G ⊆ Set.range (Subtype.val : NZ → ℤ × ℤ) := by
    intro v hv
    refine ⟨⟨v, fun h => hv ?_⟩, rfl⟩
    simp only [hG]; rw [if_pos h]
  have e2 : (G ∘ Subtype.val : NZ → ℝ) = fun q : NZ => M2 ‖triPoint ℓ q.1‖ := by
    funext q
    simp only [hG, Function.comp_apply]
    rw [if_neg q.2]
  have s1 : Summable G := by
    refine (hinj.summable_iff fun v hv => ?_).mp (e2 ▸ summable_M2 hℓ)
    by_contra h; exact hv (hsupp h)
  have t1 : ∑' v, G v = 4 * C2 ℓ := by
    rw [← hinj.tsum_eq hsupp, C2]
    have : ∑' q : NZ, G q.1 = ∑' q : NZ, M2 ‖triPoint ℓ q.1‖ := tsum_congr fun q => congrFun e2 q
    rw [this]; ring
  have e3 : cst ℓ p = G ∘ Equiv.subLeft p := funext e1
  refine ⟨?_, ?_⟩
  · rw [e3]; exact (Equiv.summable_iff _).mpr s1
  · rw [tsum_congr e1, (Equiv.subLeft p).tsum_eq G, t1]

lemma triPoint_sep {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) {p q : ℤ × ℤ} (h : p ≠ q) :
    0.88 ≤ ‖triPoint ℓ p - triPoint ℓ q‖ := by
  rw [triPoint_sub]
  exact hℓ.trans (norm_triPoint_ge (lt_of_lt_of_le (by norm_num) hℓ) ⟨p - q, sub_ne_zero.mpr h⟩)

/-- Second difference of one pair. -/
lemma pair_diff {d h : Plane} (hd : 0.88 ≤ ‖d‖) (hh : ‖h‖ ≤ 2e-6) :
    V ‖d + h‖ + V ‖d - h‖ - 2 * V ‖d‖ ≤ M2 ‖d‖ * ‖h‖ ^ 2 :=
  pair_second (lt_of_lt_of_le (by norm_num) hd) hh

lemma V_zero : V 0 = 0 := by simp [V]

/-! ### Free configurations -/

lemma excess_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → Plane) :
    excess (fun k => x (σ k)) = excess x := by
  unfold excess
  congr 1
  have h1 := sum_offdiag fun k => x (σ k)
  have h2 := sum_offdiag x
  have h3 : ∑ i, ∑ j ∈ Finset.univ.erase i, V ‖x (σ i) - x (σ j)‖ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, V ‖x i - x j‖ := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j ∈ Finset.univ.erase i, V ‖x i - x j‖)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_equiv σ (fun j => ?_) (fun j _ => rfl)
    simp [σ.injective.ne_iff]
  linarith

/-- Lemma 9.3 for free configurations. -/
theorem free_lower {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) {p : Fin N → ℤ × ℤ} (hp : Function.Injective p)
    {Λ : Set Plane} (hΛ : ∀ i, Metric.closedBall (triPoint ℓ (p i)) 1e-6 ⊆ Λ) {C β : ℝ}
    (hC0 : 0 < C) (hC : C2 ℓ ≤ C) (hβ : 0 < β) (hCβ : 1e12 ≤ C * β) :
    ENNReal.ofReal ((N.factorial : ℝ) * (π / (Real.exp 1 * C * β)) ^ N *
        Real.exp (-β * excess fun i => triPoint ℓ (p i))) ≤
      partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) excess β := by
  classical
  set c : Fin N → Plane := fun i => triPoint ℓ (p i) with hc
  have hsep : ∀ i j, i ≠ j → 0.88 ≤ ‖c i - c j‖ := fun i j h => triPoint_sep hℓ (hp.ne h)
  refine partition_ge_opt (measurable_excess N) excess_perm c hsep
    (A := fun i j => cst ℓ (p i) (p j)) (B := fun _ => 0) (fun _ _ => cst_nonneg _ _ _)
    (fun _ => le_rfl) hC0 (fun i => ?_) (fun u hu => ?_) hΛ hβ hCβ
  · obtain ⟨h1, h2⟩ := cst_sum hℓ (p i)
    rw [add_zero, ← Finset.sum_image (f := cst ℓ (p i)) (g := p) fun a _ b _ e => hp e]
    exact (h1.sum_le_tsum _ fun _ _ => cst_nonneg _ _ _).trans (by rw [h2]; linarith)
  · have key : ∀ i, ∀ j ∈ Finset.univ.erase i,
        V ‖(c + u) i - (c + u) j‖ + V ‖(c - u) i - (c - u) j‖ - 2 * V ‖c i - c j‖ ≤
          cst ℓ (p i) (p j) * ‖u i - u j‖ ^ 2 := by
      intro i j hj
      have hij := Finset.ne_of_mem_erase hj
      have e1 : (c + u) i - (c + u) j = (c i - c j) + (u i - u j) := by
        simp only [Pi.add_apply]; abel
      have e2 : (c - u) i - (c - u) j = (c i - c j) - (u i - u j) := by
        simp only [Pi.sub_apply]; abel
      rw [e1, e2, cst, if_neg (hp.ne hij)]
      refine pair_diff (hsep i j hij.symm) ((norm_sub_le _ _).trans ?_)
      have a1 := hu i
      have a2 := hu j
      norm_num at a1 a2 ⊢; linarith
    have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (key i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_offdiag] at htot
    unfold excess quadF
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    linarith

/-! ### Frozen boundary conditions -/

section Frozen

variable {t : ℝ} {S : Finset (ℤ × ℤ)}

lemma summable_V_frozen (ht : 1 ≤ t) (z : Plane) :
    Summable fun q : ℤ × ℤ => V ‖z - triPoint (spc t) q‖ := by
  obtain ⟨D⟩ := exists_localData
  obtain ⟨A, hA, -⟩ := exists_purePair
  have h1 := ((mainPair D.toAuxData).summable_v (spc_pos ht) z).mul_left t
  have h2 := (A.summable_v (spc_pos ht) z).mul_left ((aLJ ^ 12)⁻¹ * (t ^ 2 - t))
  exact (h1.add h2).congr fun q => (V_split D.toAuxData hA ht _).symm

lemma frozenEnergy_perm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (ℓ : ℝ)
    (x : κ → Plane) : frozenEnergy ℓ S (fun k => x (e k)) = frozenEnergy ℓ S x := by
  unfold frozenEnergy
  rw [← Equiv.sum_comp e fun i => ∑ j, V ‖x i - x j‖,
    ← Equiv.sum_comp e fun i => ∑' p : {p : ℤ × ℤ // p ∉ S}, V ‖x i - triPoint ℓ p.1‖]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp e fun j => V ‖x (e i) - x j‖)

lemma frozenExcess_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → Plane) :
    frozenExcess t S (fun k => x (σ k)) = frozenExcess t S x := by
  unfold frozenExcess; rw [frozenEnergy_perm σ]

lemma measurable_frozenEnergy (ht : 1 ≤ t) (S : Finset (ℤ × ℤ)) :
    Measurable fun x : Fin N → Plane => frozenEnergy (spc t) S x := by
  have hv : Measurable fun z : Plane => V ‖z‖ := measurable_V.comp measurable_norm
  unfold frozenEnergy
  refine Measurable.add (Measurable.div_const ?_ _) ?_
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · refine Finset.measurable_sum _ fun i _ => measurable_tsum_real
      (fun p => hv.comp ((measurable_pi_apply i).sub_const _)) fun x => ?_
    exact (summable_V_frozen ht (x i)).subtype _

lemma measurable_frozenExcess (ht : 1 ≤ t) (S : Finset (ℤ × ℤ)) :
    Measurable fun x : Fin N → Plane => frozenExcess t S x :=
  ((measurable_frozenEnergy ht S).sub_const _).sub_const _

/-- The perfect configuration has excess `0`. -/
lemma frozenExcess_perfect (e : Fin N ≃ S) :
    frozenExcess t S (fun i => triPoint (spc t) (e i).1) = 0 := by
  have h1 := frozenEnergy_perm (S := S) e (spc t) fun s : S => triPoint (spc t) s.1
  have h2 : N = S.card := by
    have := Fintype.card_congr e
    rwa [Fintype.card_fin, Fintype.card_coe] at this
  unfold frozenExcess
  rw [h1, Fintype.card_fin, ← h2]; ring

/-- Lemma 9.3 for frozen boundary conditions. -/
theorem frozen_lower (ht : 1 ≤ t) (hℓ : 0.88 ≤ spc t) (e : Fin N ≃ S)
    {Λ : Set Plane} (hΛ : ∀ p ∈ S, Metric.closedBall (triPoint (spc t) p) 1e-6 ⊆ Λ) {C β : ℝ}
    (hC0 : 0 < C) (hC : C2 (spc t) ≤ C) (hβ : 0 < β) (hCβ : 1e12 ≤ C * β) :
    ENNReal.ofReal ((N.factorial : ℝ) * (π / (Real.exp 1 * C * β)) ^ N) ≤
      partZ (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) (fun x => frozenExcess t S x) β := by
  classical
  set p : Fin N → ℤ × ℤ := fun i => (e i).1 with hpd
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  set c : Fin N → Plane := fun i => triPoint (spc t) (p i) with hc
  have hsep : ∀ i j, i ≠ j → 0.88 ≤ ‖c i - c j‖ := fun i j h => triPoint_sep hℓ (hp.ne h)
  have hS : ∀ i, p i ∈ S := fun i => (e i).2
  have hne : ∀ i, ∀ q : {q : ℤ × ℤ // q ∉ S}, q.1 ≠ p i := fun i q h => q.2 (h ▸ hS i)
  have h := partition_ge_opt (measurable_frozenExcess ht S) frozenExcess_perm c hsep
    (A := fun i j => cst (spc t) (p i) (p j))
    (B := fun i => ∑' q : {q : ℤ × ℤ // q ∉ S}, cst (spc t) (p i) q.1)
    (fun _ _ => cst_nonneg _ _ _) (fun _ => tsum_nonneg fun _ => cst_nonneg _ _ _) hC0
    (fun i => ?_) (fun u hu => ?_) (fun i => hΛ _ (hS i)) hβ hCβ
  · have h0 : frozenExcess t S c = 0 := frozenExcess_perfect e
    rw [h0, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  · obtain ⟨h1, h2⟩ := cst_sum hℓ (p i)
    have h3 : ∑ j ∈ Finset.univ.erase i, cst (spc t) (p i) (p j) ≤ ∑ q ∈ S, cst (spc t) (p i) q := by
      rw [← Finset.sum_image (f := cst (spc t) (p i)) (g := p) fun a _ b _ e => hp e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => cst_nonneg _ _ _
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact hS j
    have h4 : ∑' q : {q : ℤ × ℤ // q ∉ S}, cst (spc t) (p i) q.1 =
        ∑' q, cst (spc t) (p i) q - ∑ q ∈ S, cst (spc t) (p i) q := FPair.tsum_fr h1 S
    rw [h4, h2]; linarith
  · have e1 : ∀ i j, (c + u) i - (c + u) j = (c i - c j) + (u i - u j) := fun i j => by
      simp only [Pi.add_apply]; abel
    have e2 : ∀ i j, (c - u) i - (c - u) j = (c i - c j) - (u i - u j) := fun i j => by
      simp only [Pi.sub_apply]; abel
    -- mobile pairs
    have k1 : ∀ i, ∑ j, (V ‖(c + u) i - (c + u) j‖ + V ‖(c - u) i - (c - u) j‖ -
        2 * V ‖c i - c j‖) ≤ ∑ j ∈ Finset.univ.erase i, cst (spc t) (p i) (p j) * ‖u i - u j‖ ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : V ‖(c + u) i - (c + u) i‖ + V ‖(c - u) i - (c - u) i‖ - 2 * V ‖c i - c i‖ = 0 := by
        simp only [sub_self, norm_zero, V_zero]; ring
      rw [h0, zero_add]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij := Finset.ne_of_mem_erase hj
      rw [e1, e2, cst, if_neg (hp.ne hij)]
      refine pair_diff (hsep i j hij.symm) ((norm_sub_le _ _).trans ?_)
      have a1 := hu i
      have a2 := hu j
      norm_num at a1 a2 ⊢; linarith
    -- mobile-frozen pairs
    have k2 : ∀ i, ∑' q : {q : ℤ × ℤ // q ∉ S}, V ‖(c + u) i - triPoint (spc t) q.1‖ +
        ∑' q : {q : ℤ × ℤ // q ∉ S}, V ‖(c - u) i - triPoint (spc t) q.1‖ -
        2 * ∑' q : {q : ℤ × ℤ // q ∉ S}, V ‖c i - triPoint (spc t) q.1‖ ≤
          (∑' q : {q : ℤ × ℤ // q ∉ S}, cst (spc t) (p i) q.1) * ‖u i‖ ^ 2 := by
      intro i
      have s1 : Summable fun q : {q : ℤ × ℤ // q ∉ S} => V ‖(c + u) i - triPoint (spc t) q.1‖ :=
        (summable_V_frozen ht _).subtype _
      have s2 : Summable fun q : {q : ℤ × ℤ // q ∉ S} => V ‖(c - u) i - triPoint (spc t) q.1‖ :=
        (summable_V_frozen ht _).subtype _
      have s3 : Summable fun q : {q : ℤ × ℤ // q ∉ S} => 2 * V ‖c i - triPoint (spc t) q.1‖ :=
        ((summable_V_frozen ht _).subtype _).mul_left 2
      have s4 : Summable fun q : {q : ℤ × ℤ // q ∉ S} => cst (spc t) (p i) q.1 :=
        (cst_sum hℓ (p i)).1.subtype _
      rw [← tsum_mul_left, ← s1.tsum_add s2, ← (s1.add s2).tsum_sub s3, ← tsum_mul_right]
      refine ((s1.add s2).sub s3).tsum_le_tsum (fun q => ?_) (s4.mul_right _)
      have f1 : (c + u) i - triPoint (spc t) q.1 = (c i - triPoint (spc t) q.1) + u i := by
        simp only [Pi.add_apply]; abel
      have f2 : (c - u) i - triPoint (spc t) q.1 = (c i - triPoint (spc t) q.1) - u i := by
        simp only [Pi.sub_apply]; abel
      rw [f1, f2, cst, if_neg (hne i q)]
      exact pair_diff (triPoint_sep hℓ (hne i q).symm) ((hu i).trans (by norm_num))
    have t1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => k1 i
    have t2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => k2 i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at t1 t2
    unfold frozenExcess frozenEnergy quadF
    linarith

end Frozen

/-! ### Periodic boundary conditions -/

/-- Lemma 9.3 on the torus. -/
theorem per_lower {b1 b2 : ℤ × ℤ} (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) {reps : Fin N → ℤ × ℤ}
    (hbij : Function.Bijective fun q : Fin N × (ℤ × ℤ) => reps q.1 + perShift b1 b2 q.2) {C β : ℝ}
    (hC0 : 0 < C) (hC : C2 aLJ ≤ C) (hβ : 0 < β) (hCβ : 1e12 ≤ C * β) :
    ENNReal.ofReal ((N.factorial : ℝ) * (π / (Real.exp 1 * C * β)) ^ N) ≤
      partZ (volume.restrict (Set.univ.pi fun _ : Fin N => repDom reps))
        (fun x => perExcess b1 b2 x) β := by
  classical
  have ha := aLJ_pos
  have hℓ : 0.88 ≤ aLJ := le_trans (by norm_num) aLJ_bounds.1
  set c : Fin N → Plane := fun i => triPoint aLJ (reps i) with hc
  set idx : Fin N × (ℤ × ℤ) → ℤ × ℤ := fun q => reps q.1 + perShift b1 b2 q.2 with hidx
  have hlift : ∀ q, lifted b1 b2 c q = triPoint aLJ (idx q) := by
    intro q
    change ev (reps q.1) + ev (perShift b1 b2 q.2) = ev _
    rw [← ev_add]
  have hidx0 : ∀ i, idx (i, 0) = reps i := fun i => by simp [hidx, perShift]
  have hreps : Function.Injective reps := by
    intro i j h
    have := @hbij.1 (i, 0) (j, 0) (by
      change idx (i, 0) = idx (j, 0)
      rw [hidx0, hidx0, h])
    exact (Prod.mk.inj this).1
  have hsum : ∀ i, Summable (fun q => cst aLJ (reps i) (idx q)) ∧
      ∑' q, cst aLJ (reps i) (idx q) = 4 * C2 aLJ := by
    intro i
    obtain ⟨h1, h2⟩ := cst_sum hℓ (reps i)
    set E := Equiv.ofBijective _ hbij
    exact ⟨(E.summable_iff (f := cst aLJ (reps i))).mpr h1, (E.tsum_eq (cst aLJ (reps i))).trans h2⟩
  have h := partition_ge_opt (measurable_perExcess hdet)
    (fun σ x => by unfold perExcess; rw [perEnergy_perm x σ]) c
    (fun i j h => triPoint_sep hℓ (hreps.ne h))
    (A := fun i j => ∑' s, cst aLJ (reps i) (idx (j, s))) (B := fun _ => 0)
    (fun _ _ => tsum_nonneg fun _ => cst_nonneg _ _ _) (fun _ => le_rfl) hC0
    (fun i => ?_) (fun u hu => ?_) (Λ := repDom reps) (fun i => ?_) hβ hCβ
  · have h0 : perExcess b1 b2 c = 0 := perExcess_reps hbij
    rw [h0, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  · obtain ⟨h1, h2⟩ := hsum i
    have h3 := h1.tsum_prod.trans (tsum_fintype _)
    rw [add_zero]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      fun _ _ _ => tsum_nonneg fun _ => cst_nonneg _ _ _).trans ?_
    rw [← h3, h2]; linarith
  · have key : ∀ i : Fin N,
        (∑' q : Fin N × (ℤ × ℤ), V ‖(c + u) i - lifted b1 b2 (c + u) q‖) +
          (∑' q : Fin N × (ℤ × ℤ), V ‖(c - u) i - lifted b1 b2 (c - u) q‖) -
          2 * ∑' q : Fin N × (ℤ × ℤ), V ‖c i - lifted b1 b2 c q‖ ≤
            ∑ j ∈ Finset.univ.erase i, (∑' s, cst aLJ (reps i) (idx (j, s))) * ‖u i - u j‖ ^ 2 := by
      intro i
      have s1 := summable_per hdet (c + u) ((c + u) i)
      have s2 := summable_per hdet (c - u) ((c - u) i)
      have s3 := (summable_per hdet c (c i)).mul_left 2
      have hle : ∀ q : Fin N × (ℤ × ℤ), cst aLJ (reps i) (idx q) * ‖u i - u q.1‖ ^ 2 ≤
          cst aLJ (reps i) (idx q) * (2e-6) ^ 2 := fun q => by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans ?_) 2) (cst_nonneg _ _ _)
        have a1 := hu i
        have a2 := hu q.1
        norm_num at a1 a2 ⊢; linarith
      have s4 : Summable fun q : Fin N × (ℤ × ℤ) =>
          cst aLJ (reps i) (idx q) * ‖u i - u q.1‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun q => mul_nonneg (cst_nonneg _ _ _) (by positivity)) hle
          ((hsum i).1.mul_right _)
      have h5 : ∑' q : Fin N × (ℤ × ℤ), cst aLJ (reps i) (idx q) * ‖u i - u q.1‖ ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (∑' s, cst aLJ (reps i) (idx (j, s))) * ‖u i - u j‖ ^ 2 := by
        rw [s4.tsum_prod, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [sub_self, norm_zero, tsum_mul_right]
        ring
      rw [← h5, ← tsum_mul_left, ← s1.tsum_add s2, ← (s1.add s2).tsum_sub s3]
      refine ((s1.add s2).sub s3).tsum_le_tsum (fun q => ?_) s4
      have e1 : (c + u) i - lifted b1 b2 (c + u) q = (c i - lifted b1 b2 c q) + (u i - u q.1) := by
        simp only [lifted_eq, Pi.add_apply]; abel
      have e2 : (c - u) i - lifted b1 b2 (c - u) q = (c i - lifted b1 b2 c q) - (u i - u q.1) := by
        simp only [lifted_eq, Pi.sub_apply]; abel
      rw [e1, e2, hlift]
      by_cases hq : idx q = reps i
      · have hq' : q = (i, 0) := hbij.1 (by change idx q = idx (i, 0); rw [hq, hidx0])
        have d0 : c i - triPoint aLJ (idx q) = 0 := by rw [hq, sub_self]
        rw [d0, hq']
        simp only [sub_self, add_zero, norm_zero, V_zero]
        norm_num
      · rw [cst, if_neg hq]
        refine pair_diff (triPoint_sep hℓ (Ne.symm hq)) ((norm_sub_le _ _).trans ?_)
        have a1 := hu i
        have a2 := hu q.1
        norm_num at a1 a2 ⊢; linarith
    have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    unfold perExcess perEnergy quadF
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · intro z hz
    refine ⟨i, ?_⟩
    set w := z - ev (reps i) with hw
    have h2 : ‖w‖ ≤ 1e-6 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_sq_co] at h3
    have h4 : co1 w ^ 2 + co1 w * co2 w + co2 w ^ 2 ≤ 1 / 256 := by
      refine le_of_mul_le_mul_left (h3.trans ?_) (by positivity : 0 < aLJ ^ 2)
      have := le_aLJ_sq
      norm_num at this ⊢; linarith
    have key : ∀ s : ℝ, s ^ 2 ≤ 1 / 100 → s ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := by
      intro s hs
      constructor <;> nlinarith
    refine ⟨key _ ?_, key _ ?_⟩
    · nlinarith [sq_nonneg (co1 w / 2 + co2 w)]
    · nlinarith [sq_nonneg (co2 w / 2 + co1 w)]

end LJ.Local
