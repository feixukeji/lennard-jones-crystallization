import LJExp.Finite.Grid

/-!
# Pair cost of random cuts

For an ideal lattice piece we can bound the absolute cut interaction directly.
For arbitrary mobile positions we only need the negative parts, and pay the sum
of squares of the unit-cell counts. The scale is real in both estimates.
-/

open MeasureTheory Set

namespace LJ.Exp.Finite

open Low (Site)
open Local (intPt)

variable {m n u : ℝ}

/-- Cost summed over ordered pairs, including the diagonal when the weight
there is nonzero (the split indicator is then zero). -/
noncomputable def pairs {ι : Type} [Fintype ι] (w : Plane → ℝ) (u : ℝ)
    (x : ι → Plane) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, w (x i - x j) * splitCost u (x i) (x j) s

lemma mean_pairs {ι : Type} [Fintype ι] (w : Plane → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hu : 0 < u) (x : ι → Plane) :
    (∫ s in Ico (0 : ℝ) 1, pairs w u x s) ≤
      ∑ i, ∑ j, w (x i - x j) * min 1 (2 * ‖x i - x j‖ / u) := by
  have hi (i j : ι) := (integrable_split u (x i) (x j)).const_mul (w (x i - x j))
  unfold pairs
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (split_mean hu _ _) (hw _)

lemma min_scale {x a b : ℝ} (ha : 1 ≤ a) (hb : x ≤ a * b) :
    min 1 x ≤ a * min 1 b := by
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans ha), mul_one]
  exact min_le_min ha hb

lemma coord_supN (d : Site) :
    |(d.1 : ℝ)| ≤ Gen.supN d ∧ |(d.2 : ℝ)| ≤ Gen.supN d := by
  rw [Gen.supN, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

lemma tri_le_supN (d : Site) : ‖triPoint 1 d‖ ≤ 2 * Gen.supN d := by
  obtain ⟨h, h'⟩ := coord_supN d
  have h1 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h2 := sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_triPoint_sq, hexNat_cast]
  nlinarith [sq_nonneg ((d.1 : ℝ) - d.2)]

lemma bound_intPt (d : Site) : (Gen.supN d : ℝ) ≤ ‖intPt d‖ ∧ ‖intPt d‖ ≤ 2 * Gen.supN d := by
  obtain ⟨h, h'⟩ := coord_supN d
  have h1 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h2 := sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
  constructor
  · rw [Gen.supN, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact max_le (by simpa [intPt] using Local.abs_coord_le (intPt d) 0)
      (by simpa [intPt] using Local.abs_coord_le (intPt d) 1)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [Local.norm_intPt_sq]; nlinarith

lemma ideal_pairs (hn : 2 < n) (hm : n < m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ b → ∀ u : ℝ, 1 ≤ u →
      ∀ S : Finset Site, ∀ z : Plane,
      (∫ s in Ico (0 : ℝ) 1, pairs (fun v => |Gen.V m n ‖v‖|) u
        (fun i : S => z + triPoint ℓ i.1) s) ≤ C * S.card * bn n u := by
  obtain ⟨C, hC, h⟩ := cut_lattice hn
  obtain ⟨D, hD, hV⟩ := Low.SPair.abs_V_le hn hm ha
  let A := (D + 1) * (a / 2) ^ (-n) * (1 + 4 * b)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C * A, by positivity, fun ℓ hℓ hℓb u hu S z => ?_⟩
  have hu0 : 0 < u := by linarith
  have hl := ha.trans_le hℓ
  let g := fun d => |Gen.V m n ‖triPoint ℓ d‖| * min 1 (2 * ‖triPoint ℓ d‖ / u)
  have hg : ∀ d, 0 ≤ g d := fun d => by unfold g; positivity
  have h0 : g 0 = 0 := by simp [g, Low.triPoint_zero']
  obtain ⟨hs, ht⟩ := h u hu A hA.le g hg h0 (by
    intro d hd
    have h1 := hV _ (hℓ.trans (Low.norm_triPoint_pos hl hd))
    have h2 := dcy_supN hn ha hℓ hd
    have h3 : min 1 (2 * ‖triPoint ℓ d‖ / u) ≤ (1 + 4 * b) * min 1 (Gen.supN d / u) := by
      refine min_scale (by linarith) ?_
      rw [← mul_div_assoc, Gen.triPoint_one_norm ℓ hl]
      refine div_le_div_of_nonneg_right ?_ hu0.le
      linarith [mul_le_mul hℓb (tri_le_supN d) (norm_nonneg _) hb.le,
        Nat.cast_nonneg (α := ℝ) (Gen.supN d)]
    refine (mul_le_mul (h1.trans (mul_le_mul (by linarith : D ≤ D + 1) h2
      (Low.dcy_pos _ _).le (by positivity))) h3 (by positivity) (by positivity)).trans ?_
    unfold A; exact le_of_eq (by ring))
  refine (mean_pairs _ (fun v => abs_nonneg _) hu0 _).trans ?_
  simp only [add_sub_add_left_eq_sub, ← Low.triPoint_sub']
  have hrow (i : S) : ∑ j : S, g (i.1 - j.1) ≤ C * A * bn n u := by
    refine le_trans ?_ ht
    rw [← Low.tsum_site_sub g i.1, Finset.sum_coe_sort S (fun j => g (i.1 - j))]
    exact ((Equiv.subLeft _).summable_iff.mpr hs).sum_le_tsum _ fun _ _ => hg _
  refine (Finset.sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

noncomputable def cutWeight (n u : ℝ) (d : Site) : ℝ :=
  kd n (intPt d) * min 1 ((1 + ‖intPt d‖) / u)

lemma cutWeight_nonneg (n : ℝ) (hu : 1 ≤ u) (d : Site) : 0 ≤ cutWeight n u d :=
  mul_nonneg (kd_pos _ _).le (by have : 0 < u := by linarith
                                 positivity)

lemma row_cutWeight (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    ∀ (r : Site) (T : Finset Site), ∑ s ∈ T, cutWeight n u (r - s) ≤ C * bn n u := by
  obtain ⟨C, hC, h⟩ := cut_lattice hn
  refine ⟨3 * C + 1, by positivity, fun u hu r T => ?_⟩
  have hu0 : 0 < u := by linarith
  let g := fun d : Site => if d = 0 then 0 else cutWeight n u d
  have hg : ∀ d, 0 ≤ g d := fun d => by unfold g; split; exact le_rfl; exact cutWeight_nonneg _ hu _
  obtain ⟨hs, ht⟩ := h u hu 3 (by norm_num) g hg (by simp [g]) (by
    intro d hd
    have h1 : 1 ≤ Gen.supN d := by
      unfold Gen.supN; rw [Ne, Prod.ext_iff] at hd; simp only [Prod.fst_zero, Prod.snd_zero] at hd
      omega
    have h1' : (1 : ℝ) ≤ Gen.supN d := by exact_mod_cast h1
    have h2 : kd n (intPt d) ≤ (Gen.supN d : ℝ) ^ (-n) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [(bound_intPt d).1]) (by linarith)
    have h3 : min 1 ((1 + ‖intPt d‖) / u) ≤ 3 * min 1 (Gen.supN d / u) := by
      refine min_scale (by norm_num) ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith [(bound_intPt d).2]) hu0.le
    rw [show g d = cutWeight n u d from ite_eq_right hd]
    exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans (le_of_eq (by ring)))
  have he : ∀ s, cutWeight n u (r - s) = g (r - s) + if s = r then 1 / u else 0 := by
    intro s
    by_cases hsr : s = r
    · have hz : intPt 0 = 0 := by ext i; fin_cases i <;> simp [intPt]
      simp [hsr, g, cutWeight, hz, kd_zero, inv_le_one_of_one_le₀ hu]
    · simp [g, sub_ne_zero.mpr (Ne.symm hsr), hsr]
  rw [Finset.sum_congr rfl (fun s _ => he s), Finset.sum_add_distrib]
  have h1 : ∑ s ∈ T, g (r - s) ≤ C * 3 * bn n u := by
    refine le_trans ?_ ht
    rw [← Low.tsum_site_sub g r]
    exact ((Equiv.subLeft _).summable_iff.mpr hs).sum_le_tsum _ fun _ _ => hg _
  have h2 : ∑ s ∈ T, (if s = r then 1 / u else 0) ≤ bn n u := by
    rw [Finset.sum_ite_eq']
    split
    · exact inv_le_bn _ hu
    · exact (bn_pos _ hu).le
  linarith

lemma pair_weight (hn : 2 < n) : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    ∀ (N : ℕ) (x : Fin N → Plane) (T : Finset Site), (∀ i, idx (x i) ∈ T) →
      ∑ i, ∑ j, cutWeight n u (idx (x i) - idx (x j)) ≤
      C * bn n u * ∑ r ∈ T, (num x r : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := row_cutWeight hn
  refine ⟨C, hC, fun u hu N x T hT => ?_⟩
  let w := cutWeight n u
  let v := fun r => (num x r : ℝ)
  have e : ∑ i, ∑ j, w (idx (x i) - idx (x j)) =
      ∑ r ∈ T, ∑ s ∈ T, v r * (v s * w (r - s)) := by
    rw [show ∑ i, ∑ j, w (idx (x i) - idx (x j)) =
        ∑ i, (fun r => ∑ s ∈ T, v s * w (r - s)) (idx (x i)) from
        Finset.sum_congr rfl fun i _ => sum_idx hT fun s => w (idx (x i) - s),
      sum_idx hT fun r => ∑ s ∈ T, v s * w (r - s)]
    simp only [Finset.mul_sum, v]
  have he : ∀ r s, v r * (v s * w (r - s)) ≤
      v r ^ 2 * w (r - s) / 2 + v s ^ 2 * w (s - r) / 2 := by
    intro r s
    have hs : w (s - r) = w (r - s) := by
      unfold w cutWeight
      rw [intPt_sub, intPt_sub, kd_sub_comm, norm_sub_rev]
    rw [hs]
    linarith [mul_nonneg (show 0 ≤ w (r - s) from cutWeight_nonneg n hu _)
      (sq_nonneg (v r - v s))]
  have hb : ∑ r ∈ T, ∑ s ∈ T, v r ^ 2 * w (r - s) ≤ C * bn n u * ∑ r ∈ T, v r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (h u hu r T) (sq_nonneg _)
  change ∑ i, ∑ j, w (idx (x i) - idx (x j)) ≤ C * bn n u * ∑ r ∈ T, v r ^ 2
  rw [e]
  refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => he r s).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  have hsym : ∑ r ∈ T, ∑ s ∈ T, v s ^ 2 * w (s - r) =
      ∑ r ∈ T, ∑ s ∈ T, v r ^ 2 * w (r - s) := Finset.sum_comm
  rw [hsym]; linarith

/-- Attraction removed from a mobile configuration by the grid. -/
noncomputable def attraction (m n : ℝ) (z : Plane) := max 0 (-Gen.V m n ‖z‖)

noncomputable def penalty (m n u : ℝ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  ∑ i, ∑ j, attraction m n (x i - x j) * min 1 (2 * ‖x i - x j‖ / u)

theorem penalty_mobile (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (N : ℕ) (x : Fin N → Plane) (T : Finset Site), (∀ i, idx (x i) ∈ T) →
      penalty m n u x ≤ C * bn n u * ∑ r ∈ T, (num x r : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := pair_weight hn
  obtain ⟨D, hD, hv, -⟩ := V_bounds hn hm
  have hn0 : 0 ≤ n := by linarith
  let A := D * 5 ^ n * 8
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * C, by positivity, fun u hu N x T hT => ?_⟩
  have hu0 : 0 < u := by linarith
  rw [mul_assoc A, mul_assoc A]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h u hu N x T hT) hA.le)
  unfold penalty
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let d := idx (x i) - idx (x j)
  have h1 : attraction m n (x i - x j) ≤ D * 5 ^ n * kd n (intPt d) := by
    have h2 : attraction m n (x i - x j) ≤ D * kd n (x i - x j) := by
      refine max_le (mul_nonneg hD.le (kd_pos _ _).le) ?_
      unfold kd; linarith [hv _ (norm_nonneg (x i - x j))]
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (kd_cell hn0 (mem_cell_idx _) (mem_cell_idx _)) hD.le)
  have h2 : ‖x i - x j‖ ≤ 4 + ‖intPt d‖ := by
    have e : x i - x j = ((x i - intPt (idx (x i))) - (x j - intPt (idx (x j)))) + intPt d := by
      unfold d; rw [intPt_sub]; abel
    conv_lhs => rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (by linarith [norm_cell (mem_cell_idx (x i)), norm_cell (mem_cell_idx (x j))])) le_rfl)
  have h3 : min 1 (2 * ‖x i - x j‖ / u) ≤ 8 * min 1 ((1 + ‖intPt d‖) / u) := by
    refine min_scale (by norm_num) ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [norm_nonneg (intPt d)]) hu0.le
  refine (mul_le_mul h1 h3 (by positivity) (mul_nonneg (by positivity) (kd_pos _ _).le)).trans
    (le_of_eq ?_)
  change _ = A * cutWeight n u d
  unfold cutWeight A
  ring

theorem mobile_pairs (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (N : ℕ) (x : Fin N → Plane) (T : Finset Site), (∀ i, idx (x i) ∈ T) →
      (∫ s in Ico (0 : ℝ) 1, pairs (attraction m n) u x s) ≤
        C * bn n u * ∑ r ∈ T, (num x r : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := penalty_mobile hn hm
  exact ⟨C, hC, fun u hu N x T hT =>
    (mean_pairs _ (fun _ => le_max_left _ _) (zero_lt_one.trans_le hu) x).trans (h u hu N x T hT)⟩

end LJ.Exp.Finite
