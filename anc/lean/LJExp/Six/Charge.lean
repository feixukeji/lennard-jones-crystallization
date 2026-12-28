import LJExp.Six.Shell
import LJExp.TestRate

/-! # Charging squared probe errors to the excess

Take probes at the centres of disjoint squares of side `6a`. A positive
maximum witnesses a near-shell pair inside that square. Charge each such
pair once using the quadratic gap at spacing `a`, after rescaling.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local LJ.Low

variable {m n ℓ a q c L : ℝ} {S : Config} {N : ℕ}

def center (a : ℝ) (p : ℕ × ℕ) : Plane := !₂[6*a*p.1 + 3*a, 6*a*p.2 + 3*a]

lemma center_range (ha : 0 < a) (hl : ℓ ≤ a) {x : Plane} {p : ℕ × ℕ}
    (hx : ‖x - center a p‖ ≤ 2*ℓ) :
    6*a*p.1 < x 0 ∧ x 0 < 6*a*(p.1+1 : ℝ) ∧
    6*a*p.2 < x 1 ∧ x 1 < 6*a*(p.2+1 : ℝ) := by
  have h0 := abs_le.mp ((Local.abs_coord_le _ 0).trans hx)
  have h1 := abs_le.mp ((Local.abs_coord_le _ 1).trans hx)
  simp [center] at h0 h1
  constructor
  · linarith [h0.1,h0.2]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h0.1,h0.2,h1.1,h1.2]

lemma center_box (ha : 0 < a) (hl : ℓ ≤ a) {p : ℕ × ℕ}
    (hp : p ∈ Finset.range N ×ˢ Finset.range N) {x : Plane}
    (hx : ‖x - center a p‖ ≤ 2*ℓ) : x ∈ Local.square 0 (6*a*N) := by
  obtain ⟨h0,h1,h2,h3⟩ := center_range ha hl hx
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
  have h4 : (p.1:ℝ)+1 ≤ N := by exact_mod_cast (show p.1+1 ≤ N from Finset.mem_range.mp hi)
  have h5 : (p.2:ℝ)+1 ≤ N := by exact_mod_cast (show p.2+1 ≤ N from Finset.mem_range.mp hj)
  intro i
  simp only [PiLp.zero_apply, zero_add]
  fin_cases i
  · exact ⟨le_trans (by positivity) h0.le, h1.trans_le (mul_le_mul_of_nonneg_left h4 (by positivity))⟩
  · exact ⟨le_trans (by positivity) h2.le, h3.trans_le (mul_le_mul_of_nonneg_left h5 (by positivity))⟩

lemma center_unique (ha : 0 < a) (hl : ℓ ≤ a) {p p' : ℕ × ℕ} {x : Plane}
    (hx : ‖x - center a p‖ ≤ 2*ℓ) (hx' : ‖x - center a p'‖ ≤ 2*ℓ) : p = p' := by
  have aux (i j : ℕ) (h : 6*a*i < 6*a*(j+1:ℝ)) : i ≤ j := by
    have h' := (mul_lt_mul_iff_right₀ (by positivity : 0 < 6*a)).mp h
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  obtain ⟨h0,h1,h2,h3⟩ := center_range ha hl hx
  obtain ⟨h4,h5,h6,h7⟩ := center_range ha hl hx'
  exact Prod.ext (le_antisymm (aux _ _ (h0.trans h5)) (aux _ _ (h4.trans h1)))
    (le_antisymm (aux _ _ (h2.trans h7)) (aux _ _ (h6.trans h3)))

def samplesErr (ℓ q a : ℝ) (N : ℕ) (S : Config) :=
  cells N fun i j => shell ℓ q (center a (i,j)) S ^ 2

lemma samples_int {P : Measure Config} (hs : Stationary P) (hq : 0 ≤ q) (ℓ a : ℝ) (N : ℕ) :
    Integrable (samplesErr ℓ q a N) P ∧
      ∫ S, samplesErr ℓ q a N S ∂P = (N:ℝ)^2 * ∫ S, shell ℓ q 0 S ^ 2 ∂P := by
  have := hs.prob
  obtain ⟨hi,he⟩ := int_cells (P := P) (f := fun S i j => shell ℓ q (center a (i,j)) S ^ 2)
    N fun i j => shell_int hq ℓ _ P
  refine ⟨hi, he.trans ?_⟩
  simp only [shell_mean hs ℓ q (center a _), cells_const]

lemma charge (ha : 0 < a) (hl : 0 < ℓ) (hla : ℓ ≤ a) (hq : q ≤ 1/50)
    (S : Config) (N : ℕ) {P : SPair m n a}
    (hquad : ∀ v : Plane, |‖v‖^2/a^2 - 1| ≤ 1/50 → c * (‖v‖^2/a^2 - 1)^2 ≤ P.w v)
    {c₀ δ : ℝ}
    (hc : IsCfg P c₀ (range ((a/ℓ) • ptsL (6*a*N) S)) δ) :
    c * samplesErr ℓ q a N S ≤ 2*δ := by
  classical
  let I := Finset.range N ×ˢ Finset.range N
  let e := fun i => shell ℓ q (center a i) S
  let J := I.filter (fun i => 0 < e i)
  have H (i : J) : ∃ x y, (x,y) ∈ tested ℓ q (center a i.1) S ∧ err ℓ x y = e i.1 :=
    shell_witness (Finset.mem_filter.mp i.2).2
  choose x y hp he using H
  let b := a / ℓ
  have hb : 0 < b := div_pos ha hl
  let f (i : J) := (b • x i, b • y i)
  have hf : Function.Injective f := by
    intro i j hij
    have h : x i = x j := smul_right_injective Plane hb.ne' (congrArg Prod.fst hij)
    apply Subtype.ext
    have hi : ‖x i - center a i.1‖ ≤ 2*ℓ := (hp i).2.2.1
    rw [h] at hi
    exact center_unique ha hla hi (hp j).2.2.1
  have mem (i : J) (v : Plane) (hv : v ∈ S.1) (hd : ‖v - center a i.1‖ ≤ 2*ℓ) :
      b • v ∈ range ((a/ℓ) • ptsL (6*a*N) S) := by
    obtain ⟨k,hk⟩ := exists_ptsL hv (center_box ha hla (Finset.mem_filter.mp i.2).1 hd)
    exact ⟨k, by rw [Pi.smul_apply, hk]⟩
  have ne (i : J) : (f i).1 ≠ (f i).2 := by
    intro h
    have h1 := smul_right_injective Plane hb.ne' (show b • x i = b • y i from h)
    have h2 : err ℓ (x i) (y i) ≤ q := (hp i).2.2.2.2
    simp [err, h1] at h2
    linarith
  have gap (i : J) : c * (e i.1)^2 ≤ P.w ((f i).1 - (f i).2) := by
    have h1 : ‖(f i).1 - (f i).2‖^2 / a^2 = ‖x i-y i‖^2 / ℓ^2 := by
      dsimp only [f]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hb.le]
      unfold b; field_simp
    rw [← he, err, sq_abs, ← h1]
    apply hquad
    rw [h1]
    exact (hp i).2.2.2.2.trans hq
  obtain ⟨G, -, hG, h0, hs, hg, -⟩ := Low.exists_sqrt P.K P.kpos one_pos
  obtain ⟨Γ, -, -, -, hk⟩ := hc.k1 G (G.rapid hs hg) hG h0
  have h1 := hk (Finset.univ.image f) (by
    intro p hp'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'
    exact ⟨mem i _ (hp i).1 (hp i).2.2.1, mem i _ (hp i).2.1 (hp i).2.2.2.1, ne i⟩)
  rw [Finset.sum_image hf.injOn] at h1
  have h2 : samplesErr ℓ q a N S = ∑ i : J, (e i.1)^2 := by
    rw [Finset.sum_coe_sort J (fun i => (e i)^2)]
    unfold J
    rw [Finset.sum_filter_of_ne (by
      intro i _ hn
      exact lt_of_le_of_ne (shell_nn _ _ _ _) (fun h => hn (by rw [← h]; norm_num)))]
    exact (Finset.sum_product (Finset.range N) (Finset.range N) (fun i => (e i)^2)).symm
  rw [h2, Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => gap i)).trans
    ((le_add_of_nonneg_right (integral_nonneg (fun x => sq_nonneg (Γ x)))).trans h1)

/-- The quadratic constant is needed only at the optimal lattice spacing. -/
theorem charge_free (hn : 2 < n) (hm : n < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ q : ℝ, q ≤ 1/50 →
      ∀ (S : Config) (N : ℕ), c * samplesErr ℓ q (Gen.spacing m n) N S ≤
        2 * Gen.excess m n ((Gen.spacing m n / ℓ) • ptsL (6*Gen.spacing m n*N) S) := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨P,hP,_⟩ := exists_good hn hm ha le_rfl
  obtain ⟨c₀, _, hfree⟩ := isCfg_free hn hm P (hP rfl)
  obtain ⟨c, hc, hquad⟩ := P.quad
  refine ⟨c,hc,fun ℓ hl hla q hq S N => charge ha hl hla hq S N (P := P) (c₀ := c₀) hquad ?_⟩
  exact hfree _ _ ((smul_right_injective Plane (div_pos ha hl).ne').comp (ptsL_injective _ _))

end LJ.Exp.Six
