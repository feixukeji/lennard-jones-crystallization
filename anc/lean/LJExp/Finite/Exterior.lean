import LJExp.Finite.Boundary

/-!
# Interaction across the boundary of an arbitrary lattice piece

Sum first by the vector of the bond. The two coordinate exit counts give a
bound linear in the length of that vector; the total number of sites gives a
second bound, valid for long bonds. This works for disconnected sets as well.
-/

namespace LJ.Exp.Finite

open Low (Site bdS dcy)

variable {m n ℓ a u : ℝ} {S : Finset Site}

lemma bdS_sum (hn : 2 < n) (hℓ : 0 < ℓ) (S : Finset Site) :
    bdS n ℓ S = ∑' d : Site, (Gen.exits S d : ℝ) * dcy n (triPoint ℓ d) := by
  classical
  let f := fun (i d : Site) => if i - d ∉ S then dcy n (triPoint ℓ d) else 0
  have he : ∀ i : S, (∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) =
      ∑' d, f i.1 d := by
    intro i
    refine (tsum_subtype {p : Site | p ∉ S} (fun p => dcy n (triPoint ℓ i.1 - triPoint ℓ p))).trans ?_
    rw [← (Equiv.subLeft i.1).tsum_eq]
    refine tsum_congr fun d => ?_
    simp only [Set.indicator, Equiv.subLeft_apply, Set.mem_ofPred_eq, ← Low.triPoint_sub',
      sub_sub_cancel, f]
  have hs : ∀ i, Summable (f i) := fun i =>
    Summable.of_norm_bounded (Low.summable_dcy_zero hℓ hn).norm fun d => by
      unfold f; split_ifs <;> simp
  unfold bdS
  simp_rw [he]
  rw [Finset.sum_coe_sort S (fun i => ∑' d, f i d),
    ← Summable.tsum_finsetSum fun i _ => hs i]
  refine tsum_congr fun d => ?_
  rw [Gen.exits, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]

lemma exits_unit (S : Finset Site) (v : Site) (hv : v.1.natAbs + v.2.natAbs = 1) :
    Gen.exits S v ≤ bdry S := by
  rw [bdry_eq, Gen.exits]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
  exact mem_edge h1 h2 (by
    rw [show p - v - p = -v by abel, Local.triPoint_neg, norm_neg, norm_unit v hv])

lemma dcy_supN (hn : 2 < n) (ha : 0 < a) (hℓ : a ≤ ℓ) {d : Site} (hd : d ≠ 0) :
    dcy n (triPoint ℓ d) ≤ (a / 2) ^ (-n) * (Gen.supN d : ℝ) ^ (-n) := by
  have hd' : 0 < Gen.supN d := by
    unfold Gen.supN; rw [Ne, Prod.ext_iff] at hd; simp only [Prod.fst_zero, Prod.snd_zero] at hd
    omega
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  rw [Gen.triPoint_one_norm _ (ha.trans_le hℓ)]
  nlinarith [supN_le_norm d, norm_nonneg (triPoint 1 d)]

/-- Uniform estimate for spacings `ℓ ≥ a`. `b` is an upper bound on each
of the two coordinate exit counts, in units of sites. -/
theorem exterior (hn : 2 < n) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, ∀ b : ℝ, 0 ≤ b →
    (Gen.exits S (1, 0) : ℝ) ≤ b → (Gen.exits S (0, 1) : ℝ) ≤ b →
    ∀ u : ℝ, 1 ≤ u → bdS n ℓ S ≤ C * (S.card + 2 * u * b) * bn n u := by
  obtain ⟨C, hC, h⟩ := cut_lattice hn
  refine ⟨C * (a / 2) ^ (-n), by positivity, fun ℓ hℓ S b hb hb₁ hb₂ u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  let g := fun d => (Gen.exits S d : ℝ) * dcy n (triPoint ℓ d)
  let A := S.card + 2 * u * b
  have hA : 0 ≤ A := by unfold A; positivity
  have hx : ∀ d, (Gen.exits S d : ℝ) ≤ A * min 1 (Gen.supN d / u) := by
    intro d
    rw [mul_min_of_nonneg _ _ hA, mul_one]
    refine le_min ((Nat.cast_le.mpr (Gen.exits_le_card _ _)).trans
      (le_add_of_nonneg_right (by positivity))) ?_
    let B := max (Gen.exits S (1, 0)) (Gen.exits S (0, 1))
    have hB : (B : ℝ) ≤ b := by rw [show (B : ℝ) = _ from Nat.cast_max _ _]; exact max_le hb₁ hb₂
    have hd : (Gen.exits S d : ℝ) ≤ 2 * (Gen.supN d : ℝ) * B := by
      exact_mod_cast Gen.exits_le S (le_max_left _ _) (le_max_right _ _) d
    calc
      _ ≤ 2 * (Gen.supN d : ℝ) * b := hd.trans (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = 2 * u * b * (Gen.supN d / u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  have h1 : ∀ d, d ≠ 0 → g d ≤ A * (a / 2) ^ (-n) * (Gen.supN d : ℝ) ^ (-n) *
      min 1 (Gen.supN d / u) := by
    intro d hd
    exact (mul_le_mul (hx d) (dcy_supN hn ha hℓ hd) (Low.dcy_pos _ _).le (by positivity)).trans
      (le_of_eq (by ring))
  rw [bdS_sum hn (ha.trans_le hℓ)]
  have hg : ∀ d, 0 ≤ g d := fun d => mul_nonneg (Nat.cast_nonneg _) (Low.dcy_pos _ _).le
  exact (h u hu _ (by positivity) g hg (by simp [g, Gen.exits_zero]) h1).2.trans
    (le_of_eq (by unfold A; ring))

theorem frozen_exterior (hn : 2 < n) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, ∀ u : ℝ, 1 ≤ u →
      bdS n ℓ S ≤ C * (S.card * bn n u + u ^ 2 * bdry S) := by
  obtain ⟨C, hC, h⟩ := exterior hn ha
  refine ⟨2 * C, by positivity, fun ℓ hℓ S u hu => ?_⟩
  refine (h ℓ hℓ S (bdry S) (by positivity) (Nat.cast_le.mpr (exits_unit _ _ rfl))
    (Nat.cast_le.mpr (exits_unit _ _ rfl)) u hu).trans ?_
  have h1 := (bn_antitone hn le_rfl hu).trans (bn_one n).le
  have h2 : u * bn n u ≤ u ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * bdry S by positivity),
    mul_nonneg (show 0 ≤ C * S.card by positivity) (bn_pos n hu).le]

/-- Uniform bound on the missing *absolute* interaction, for all three types
of lattice pieces. -/
theorem absolute_exterior (hn : 2 < n) (hm : n < m) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, ∀ b : ℝ, 0 ≤ b →
    (Gen.exits S (1, 0) : ℝ) ≤ b → (Gen.exits S (0, 1) : ℝ) ≤ b →
    ∀ u : ℝ, 1 ≤ u →
      (∑ i : S, ∑' p : {p : Site // p ∉ S}, |Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖|) ≤
        C * (S.card + 2 * u * b) * bn n u := by
  obtain ⟨D, hD, h⟩ := Low.SPair.abs_V_le hn hm ha
  obtain ⟨C, hC, h'⟩ := exterior hn ha
  refine ⟨(D + 1) * C, by positivity, fun ℓ hℓ S b hb h₁ h₂ u hu => ?_⟩
  have hl := ha.trans_le hℓ
  rw [mul_assoc (D + 1), mul_assoc (D + 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h' ℓ hℓ S b hb h₁ h₂ u hu) (by positivity))
  rw [bdS, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p => ?_) ((Low.summable_V hn hm hl _).subtype _).abs
    (((Low.summable_dcy hl hn _).subtype _).mul_left _)
  refine (h _ ?_).trans (mul_le_mul_of_nonneg_right (by linarith) (Low.dcy_pos _ _).le)
  rw [← Low.triPoint_sub']
  exact hℓ.trans (Low.norm_triPoint_pos hl (sub_ne_zero.mpr fun e => p.2 (e ▸ i.2)))

end LJ.Exp.Finite
