import LJExp.Six.Strip
import LJExp.Six.Probability

/-! # Choosing the grid in the direction of the two probes -/

noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q : ℝ} {p : Field Plane} {N k : ℕ} {S : Config} {r : Field ℝ}

lemma near_loss (hl : 0 < ℓ) (h : Samples ℓ S (1+1) 1 p r) (hq : ∀ i j, r i j ≤ q) :
    loss ℓ q S p 1 0 0 ≤ 14000000000 * four (cost 1 r) 0 0 := by
  obtain ⟨T, g⟩ := h.chart hl
  let i : ℕ := 0
  let j : ℕ := 0
  have h1 := g.good i (by omega) j (by omega)
  have h2 := g.good (i+1) (by omega) j (by omega)
  have h3 := (Tile.sharp hl h1 h2 (h.step₁ i j) (g.link₁ i (by omega) j (by omega))).1
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have n (a b) : 0 ≤ cost 1 r a b := by unfold cost; positivity
  have h5 : r i j^2 + r (i+1) j^2 ≤ four (cost 1 r) i j := by
    have he : cost 1 r i j = r (i+1) j ^ 2 + r i j ^ 2 := rfl
    unfold four; linarith [n i (j+1), n (i+1) j, n (i+1) (j+1)]
  apply (h1.1.correlation h2.1 hl (hq _ _) (hq _ _)).trans
  nlinarith [sq_nonneg (r i j-r (i+1) j), sq_nonneg (r i j), sq_nonneg (r (i+1) j)]

def factor (k : ℕ) : ℝ := if k = 1 then 0 else 640000

def Grid (ℓ q : ℝ) (y : Plane) (k : ℕ) (p : Field Plane) : Prop :=
  (∀ i j, p (i+k) j = ℓ • y + p i j) ∧
  ∀ (S : Config) (r : Field ℝ), (∀ i j, 0 ≤ r i j) → (∀ i j, r i j ≤ q) → ∀ i j,
    (∀ a ≤ 1+k, ∀ b ≤ 1, Clean ℓ (r (i+a) (j+b)) S (p (i+a) (j+b))) →
    loss ℓ q S p k i j ≤ factor k * curl (hor ℓ S p r k) (ver ℓ S p r k) i j +
      14000000000 * four (cost k r) i j

theorem grid_exists (hl : 0 < ℓ) (hq : q ≤ 1/100000) (y : Plane) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 40*(1+‖y‖) ∧ ∃ p, Grid ℓ q y k p := by
  let k := ⌊20 * ‖y‖⌋₊ + 1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (k : ℝ) ≤ 20 * ‖y‖ + 1 := by
    unfold k; push_cast; linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ 20 * ‖y‖)]
  have hk2 : 20 * ‖y‖ < (k : ℝ) := by
    unfold k; push_cast; exact Nat.lt_floor_add_one _
  let e := (k : ℝ)⁻¹ • (ℓ • y)
  let f : Plane := !₂[-e 1, e 0]
  let p : Field Plane := fun i j => i • e + j • f
  have hor (i j : ℕ) : p (i+1) j - p i j = e := by
    simp only [p, add_smul, one_smul]; abel
  have ver (i j : ℕ) : p i (j+1) - p i j = f := by
    simp only [p, add_smul, one_smul]; abel
  have hfe : toC f = toC e * Complex.I := by
    apply Complex.ext <;> simp [toC, f]
  have hf : ‖f‖ = ‖e‖ := by
    rw [← norm_toC, hfe, norm_mul, Complex.norm_I, mul_one, norm_toC]
  have he : ‖e‖ = (k:ℝ)⁻¹ * (ℓ * ‖y‖) := by
    unfold e
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)]
  have hstep : ‖e‖ ≤ ℓ/10 := by
    rw [he, inv_mul_eq_div, div_le_iff₀ hk']
    nlinarith [mul_le_mul_of_nonneg_left hk2.le hl.le, norm_nonneg y]
  refine ⟨k, hk, by linarith [norm_nonneg y], p, fun i j => ?_, ?_⟩
  · unfold p
    rw [add_smul, show k • e = ℓ • y by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; unfold e; rw [smul_inv_smul₀ hk'.ne']]
    abel
  intro S r hr hr' i j hc
  have hs : Samples ℓ S (1+k) 1 (move p i j) (move r i j) :=
    ⟨hc, fun _ _ => hr _ _, fun _ _ => (hr' _ _).trans hq,
      fun a b => by simp only [move, ← Nat.add_assoc, hor]; exact hstep,
      fun a b => by simp only [move, ← Nat.add_assoc, ver, hf]; exact hstep⟩
  have hr'' (a b) : move r i j a b ≤ q := hr' _ _
  rw [← loss_move, ← cost_move, ← flux_move]
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h, factor, ite_eq_left rfl, zero_mul, zero_add]
    rw [← h] at hs
    exact near_loss hl hs hr''
  have hk3 : (2:ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨T,g⟩ := hs.chart hl
  rw [← flux_eq hl hs g, factor, ite_eq_right h.ne']
  refine cell_loss hl hs g (v := Z ℓ e) ⟨?_, fun a b => ?_, fun a b => ?_⟩ hr'' (by decide) (by decide)
  · rw [Z_norm hl, he, le_div_iff₀ hl, inv_mul_eq_div, le_div_iff₀ hk']
    have h4 : (k:ℝ) ≤ 40 * ‖y‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hl.le]
  · simp only [move, ← Nat.add_assoc, ← Z_sub, hor]
  · simp only [move, ← Nat.add_assoc, ← Z_sub, ver]
    rw [Z, hfe, Z]; ring

/-- A strip has two rows and `k+2` columns. -/
def exception (ℓ q : ℝ) (p : Field Plane) (k i j : ℕ) : Set Config :=
  ⋃ a ∈ Finset.range (1+k+1), ⋃ b ∈ Finset.range 2, bad ℓ q (p (i+a) (j+b))

def fails (ℓ q : ℝ) (p : Field Plane) (k : ℕ) (S : Config) : Field ℝ :=
  fun i j => (exception ℓ q p k i j).indicator 1 S

/-- The only cost on a failed strip is one correlation and four signed
areas of size at most `2k`. All interior edges still cancel exactly. -/
theorem rigid {y : Plane} (g : Grid ℓ q y k p) (hk : 1 ≤ k) (N : ℕ)
    (hr : ∀ i j, 0 ≤ r i j) (hr' : ∀ i j, r i j ≤ q)
    (hc : ∀ i j, Clean ℓ q S (p i j) → Clean ℓ (r i j) S (p i j)) :
    cells N (loss ℓ q S p k) ≤ 5120000 * N * k +
      14000000000 * cells N (four (cost k r)) + (5120002 * k) * cells N (fails ℓ q p k S) := by
  classical
  let X := hor ℓ S p r k
  let Y := ver ℓ S p r k
  have hx (i j) : |X i j| ≤ 2*k := hor_le _ _ _ _ _ _ _
  have hy (i j) : |Y i j| ≤ 2*k := ver_le _ _ _ _ _ _ _
  have hf : 0 ≤ factor k ∧ factor k ≤ 640000 := by unfold factor; split <;> norm_num
  have point (i j) : loss ℓ q S p k i j ≤ factor k * curl X Y i j +
      14000000000 * four (cost k r) i j + (5120002 * k) * fails ℓ q p k S i j := by
    by_cases he : S ∈ exception ℓ q p k i j
    · have h1 : -(8 * (k:ℝ)) ≤ curl X Y i j := by
        unfold curl
        linarith [(abs_le.mp (hx i (j+1))).2, (abs_le.mp (hx i j)).1,
          (abs_le.mp (hy (i+1) j)).1, (abs_le.mp (hy i j)).2]
      have h2 := (Complex.abs_re_le_norm _).trans (product_norm ℓ q (p (i+k) j) (p i j) S)
      have h3 : 0 ≤ four (cost k r) i j := by unfold four cost; positivity
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [fails, Set.indicator_of_mem he, Pi.one_apply, mul_one, loss]
      linarith [(abs_le.mp h2).1, mul_le_mul_of_nonneg_left h1 hf.1,
        mul_le_mul_of_nonneg_right hf.2 (Nat.cast_nonneg (α := ℝ) k)]
    · rw [fails, Set.indicator_of_notMem he, mul_zero, add_zero]
      refine g.2 S r hr hr' i j fun a ha b hb => hc _ _ ?_
      by_contra hbad
      exact he (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega),
        Set.mem_iUnion₂.mpr ⟨b, Finset.mem_range.mpr (by omega), hbad⟩⟩)
  have h := cells_mono (N := N) (f := loss ℓ q S p k)
    (g := fun i j => factor k * curl X Y i j + 14000000000 * four (cost k r) i j +
      (5120002 * k) * fails ℓ q p k S i j) (fun i _ j _ => point i j)
  rw [cells_add, cells_add, cells_mul, cells_mul, cells_mul] at h
  linarith [mul_le_mul_of_nonneg_left (total_curl hx hy N) hf.1,
    mul_le_mul_of_nonneg_right hf.2 (show 0 ≤ (N:ℝ)*k by positivity)]

end LJ.Exp.Six
