import LJExp.Uniform

/-! # Decoupled grand canonical weights in a tiling by half-open squares -/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.PressureSize

open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n β μ L : ℝ} {k : ℕ}

noncomputable def tile (L : ℝ) (i : Site) : Set Plane := Local.square (L • intPt i) L

private lemma mem_tile (hL : 0 < L) {x : Plane} {i : Site} :
    x ∈ tile L i ↔ (⌊x 0 / L⌋, ⌊x 1 / L⌋) = i := by
  have key (u : ℝ) (a : ℤ) (h : L * (a : ℝ) ≤ u ∧ u < L * (a : ℝ) + L) : ⌊u / L⌋ = a := by
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> linarith [h.1, h.2]
  constructor
  · intro hx
    apply Prod.ext
    · exact key _ _ (by simpa [intPt] using hx 0)
    · exact key _ _ (by simpa [intPt] using hx 1)
  · rintro rfl
    exact mem_grid hL x

lemma tiles_disjoint (hL : 0 < L) (k : ℕ) : (box0 k : Set Site).PairwiseDisjoint (tile L) :=
  fun _ _ _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    hij (((mem_tile hL).mp hi).symm.trans ((mem_tile hL).mp hj))

lemma tiles_cover (hL : 0 < L) (k : ℕ) :
    ⋃ i ∈ box0 k, tile L i = Local.square 0 (k * L) := by
  ext x
  have key (u : ℝ) : (0 ≤ ⌊u / L⌋ ∧ ⌊u / L⌋ < (k : ℤ)) ↔ 0 ≤ u ∧ u < k * L := by
    rw [Int.floor_lt, Int.cast_natCast, div_lt_iff₀ hL]
    rw [Int.floor_nonneg, le_div_iff₀ hL, zero_mul]
  rw [mem_iUnion₂]
  simp only [mem_tile hL, exists_prop, exists_eq_right', mem_boxK, key, Local.square,
    Set.mem_ofPred_eq, Fin.forall_fin_two, PiLp.zero_apply, zero_add]

open Classical in
lemma sum_tiles (hL : 0 < L) {X : Finset Plane} (hX : (X : Set Plane) ⊆ Local.square 0 (k * L))
    (f : Plane → ℝ) :
    ∑ i ∈ box0 k, ∑ x ∈ X.filter (· ∈ tile L i), f x = ∑ x ∈ X, f x := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩
      exact hx
    · intro hx
      have hx' := hX hx
      rw [← tiles_cover hL k, mem_iUnion₂] at hx'
      obtain ⟨i, hi, hxi⟩ := hx'
      exact ⟨i, hi, hx, hxi⟩
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (tiles_disjoint hL k hi hj hij)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

open Classical in
/-- The product of free weights, omitting interactions between different tiles. -/
noncomputable def tileWeight (m n β μ L : ℝ) (k : ℕ) (X : Finset Plane) : ℝ≥0∞ :=
  ∏ i ∈ box0 k, gW m n β μ (X.filter (· ∈ tile L i))

private lemma gW_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) :
    ∃ B : ℝ≥0∞, 1 ≤ B ∧ B ≠ ⊤ ∧ ∀ X, gW m n β μ X ≤ B ^ X.card := by
  let t := max (β * (μ - Gen.e m n)) 0
  have ht : 0 ≤ t := le_max_right _ _
  refine ⟨ENNReal.ofReal (Real.exp t), ?_, ENNReal.ofReal_ne_top, fun X => ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr ht)
  rw [gW, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have e := mul_le_mul_of_nonneg_left (EF_ge hn hm X) hb.le
  have h := mul_le_mul_of_nonneg_left (show β * (μ - Gen.e m n) ≤ t from le_max_left _ _)
    (Nat.cast_nonneg (α := ℝ) X.card)
  linarith

private lemma tile_integral (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ L : ℝ) (i : Site) :
    cI (tile L i) (gW m n β μ) ≤ ENNReal.ofReal (Real.exp (lX m n β μ L)) := by
  rw [← GB.cI_eq_lX hn hm hb, ← cI_translate (squareBox L) (-(L • intPt i))
    (fun κ _ x => GB.gW_shift m n β μ _ x)]
  refine cI_mono_set ?_ _
  intro x hx
  rw [mem_preimage]
  intro j
  have h := hx j
  rw [PiLp.add_apply, PiLp.neg_apply]
  constructor <;> linarith [h.1, h.2]

lemma poisson_tiles (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) (hL : 0 < L) (k : ℕ) :
    poissonInt (Local.square 0 (k * L)) (fun _ x => tileWeight m n β μ L k (im x)) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * lX m n β μ L - (k * L) ^ 2)) := by
  classical
  obtain ⟨B, hB, hBt, hF⟩ := gW_bound hn hm hb μ
  have h := cI_prod_le (box0 k) (D := tile L) (fun _ _ => measurableSet_square _ _)
    (fun i _ => by rw [tile, volume_square _ hL.le]; exact ENNReal.ofReal_ne_top)
    (tiles_disjoint hL k) (F := fun _ => gW m n β μ) hB hBt (fun _ _ => hF)
  rw [tiles_cover hL k] at h
  have h₁ := h.trans (Finset.prod_le_pow_card _ _ _ fun i _ => tile_integral hn hm hb μ L i)
  rw [card_box0, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_pow] at h₁
  have e (N : ℕ) : (univ.pi fun _ : Fin N => Local.square 0 (k * L)) =
      {x : Fin N → Plane | ∀ i, x i ∈ Local.square 0 (k * L)} := by ext x; simp
  rw [poissonInt, volume_square _ (by positivity : 0 ≤ (k : ℝ) * L),
    ENNReal.toReal_ofReal (sq_nonneg _), sub_eq_neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [e]
  exact mul_le_mul_right h₁ _

end LJ.Exp.PressureSize
