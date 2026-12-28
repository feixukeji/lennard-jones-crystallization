import LJExp.DefectMeasure
import LJExp.Expansion
import LJLow.Struct

/-!
# Interior defects and the static excess

Inside a finite observation window a failed fine test can be charged to
a failed coarse test or to a bond whose minorant gap is bounded below.
The configuration completing the window can be infinite.
-/

open MeasureTheory Set Filter
open scoped ENNReal
namespace LJ.Exp.Static
open LJ LJ.Low LJ.Local

variable {m n ℓ c₀ c τ R ε δ : ℝ} {X Z : Finset Plane} {Y : Set Plane}

private lemma separated {x y : Plane} (hℓ : 0 < ℓ)
    (hx : HexS ℓ (1 / 50) Y x) (hy : y ∈ Y) (hne : x ≠ y) :
    ℓ / 2 ≤ ‖x - y‖ := by
  rw [norm_sub_rev]
  by_contra! h
  obtain ⟨ν, -, hcover, hlen, -⟩ := hx
  obtain ⟨k, rfl⟩ := hcover y hy hne.symm (by linarith)
  nlinarith [(abs_le.mp (hlen k)).1, norm_nonneg (ν k - x)]

private lemma cover_count {d : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    {T B : Finset Plane} (hZ : (Z : Set Plane) ⊆ Y)
    (hsep : ∀ x ∈ Z, x ∉ B → HexS ℓ (1 / 50) Y x)
    (h : ∀ x ∈ Z, ∃ y ∈ T, ‖x - y‖ ≤ d) :
    (Z.card : ℝ) ≤ B.card + T.card * (1 + 2 * d / (ℓ / 2)) ^ 2 := by
  classical
  let A := fun y => (Z \ B).filter fun x => ‖x - y‖ ≤ d
  have hsub : Z ⊆ B ∪ T.biUnion A := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Finset.mem_union_left _ hb
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy,
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hb⟩, hxy⟩⟩)
  have hA (y : Plane) : ((A y).card : ℝ) ≤ (1 + 2 * d / (ℓ / 2)) ^ 2 := by
    refine card_le_disc (half_pos hℓ) hd (A y) id ?_ y fun _ hx => (Finset.mem_filter.mp hx).2
    intro x hx z hz hne
    obtain ⟨hx', hb⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1
    have hz' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
    exact separated hℓ (hsep x hx' hb) (hZ hz') hne
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  refine le_trans (Nat.cast_le.mpr h2) ?_
  rw [Nat.cast_add, Nat.cast_sum]
  refine add_le_add_right ((Finset.sum_le_sum fun y _ => hA y).trans ?_) _
  rw [Finset.sum_const, nsmul_eq_mul]

private lemma expensive_bonds (S : SPair m n ℓ) (h : IsCfg S c₀ Y δ)
    {a : ℝ} (ha : 0 < a) (E : Finset (Plane × Plane))
    (hE : ∀ p ∈ E, p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2 ∧ a ≤ S.w (p.1 - p.2)) :
    (E.card : ℝ) ≤ 2 * δ / a := by
  obtain ⟨G, -, hG, h0, hs, hc, -⟩ := Low.exists_sqrt S.K S.kpos one_pos
  obtain ⟨Γ, -, -, -, hk⟩ := h.k1 G (G.rapid hs hc) hG h0
  have h1 := hk E (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1, (hE p hp).2.2.1⟩)
  have h2 : E.card * a ≤ ∑ p ∈ E, S.w (p.1 - p.2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (hE p hp).2.2.2
  rw [le_div_iff₀ ha]
  linarith [show 0 ≤ ∫ x, Γ x ^ 2 from integral_nonneg fun _ => sq_nonneg _]

private lemma fine_test (S : SPair m n ℓ) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hquad : ∀ z : Plane, |‖z‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 →
      c * (‖z‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ S.w z)
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 50) {y : Plane} (hy : y ∈ X)
    (hne : ∀ z, ‖z - y‖ ≤ 13 / 10 * ℓ → (z ∈ Y ↔ z ∈ X))
    (hcoarse : HexS ℓ (1 / 50) Y y)
    (hsmall : ∀ p ∈ X.offDiag, ‖p.1 - y‖ ≤ 13 / 10 * ℓ → S.w (p.1 - p.2) ≤ c * τ ^ 2) :
    HexS ℓ τ (X : Set Plane) y := by
  classical
  let A := X.filter fun z => ‖z - y‖ ≤ 13 / 10 * ℓ
  have near (z) (hz : ‖z - y‖ ≤ 13 / 10 * ℓ) : z ∈ (A : Set Plane) ↔ z ∈ X :=
    (Finset.mem_filter).trans (and_iff_left hz)
  have hA : HexS ℓ (1 / 50) (A : Set Plane) y :=
    HexS.congr_near hℓ le_rfl (fun z hz => (hne z hz).trans (near z hz).symm) hcoarse
  have hy' : y ∈ A := (near y (by rw [sub_self, norm_zero]; positivity)).mpr hy
  refine HexS.congr_near hℓ hτ' near
    (SPair.upgrade hℓ hc hτ.le le_rfl hquad ?_ hy' hA)
  intro p hp
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
  exact hsmall p (Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1,
    (Finset.mem_filter.mp h2).1, h3⟩) (Finset.mem_filter.mp h1).2

/-- Static bound for the number of defective centres. `Y` may differ
from `X` outside a fixed neighbourhood of each centre. -/
theorem interior (S : SPair m n ℓ) (hℓ : 0 < ℓ) (hc₀ : 0 < c₀)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ (X Z : Finset Plane) (Y : Set Plane) (δ : ℝ),
      (X : Set Plane) ⊆ Y → IsCfg S c₀ Y δ → Z ⊆ X →
      (∀ x ∈ Z, ∀ z, ‖z - x‖ ≤ d → (z ∈ Y ↔ z ∈ X)) →
      (∀ x ∈ Z, ∀ hx : x ∈ X, ¬ Good R ε
        (fun y : X => (aLJ / ℓ) • (y : Plane)) ⟨x, hx⟩) →
      (Z.card : ℝ) ≤ C * δ := by
  classical
  have ha := aLJ_pos
  let e := min ε (aLJ / 4)
  have he : 0 < e := lt_min hε (by positivity)
  let τ := tauR R e
  have hτ : 0 < τ := tauR_pos hR he
  have hτ' : τ ≤ 1 / 50 := min_le_left _ _
  let k := nuR R
  have hk : (0 : ℝ) < k := by exact_mod_cast nuR_pos hR
  have ht : 11 * aLJ * τ * (k : ℝ) ^ 2 ≤ e := by
    have h : τ ≤ e / (11 * aLJ * (k : ℝ) ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let r : ℝ := 103 / 100 * k * ℓ
  let d : ℝ := r + 13 / 10 * ℓ
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨c, hc, hquad⟩ := S.quad
  let a := c * τ ^ 2
  have hapos : 0 < a := by unfold a; positivity
  let F := (1 + 2 * d / (ℓ / 2)) ^ 2
  refine ⟨d, 1 / c₀ + (1 / c₀ + 2 / a) * F, hd, by unfold F; positivity,
    fun X Z Y δ hXY hcfg hZX hnear hbad => ?_⟩
  let B := X.filter fun x => ¬ HexS ℓ (1 / 50) Y x
  let E := X.offDiag.filter fun p => a < S.w (p.1 - p.2)
  let T := B ∪ E.image Prod.fst
  have hB : (B.card : ℝ) ≤ δ / c₀ := by
    rw [le_div_iff₀ hc₀, mul_comm]
    exact hcfg.k2 B fun x hx =>
      ⟨hXY (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hE : (E.card : ℝ) ≤ 2 * δ / a := by
    refine expensive_bonds S hcfg hapos E ?_
    intro p hp
    obtain ⟨hp', hpw⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp'
    exact ⟨hXY h1, hXY h2, h3, hpw.le⟩
  have hT : (T.card : ℝ) ≤ δ / c₀ + 2 * δ / a := by
    have h : T.card ≤ B.card + E.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact (show (T.card : ℝ) ≤ B.card + (E.card : ℝ) by exact_mod_cast h).trans (add_le_add hB hE)
  have hsep (x) (hx : x ∈ X) (hb : x ∉ B) : HexS ℓ (1 / 50) Y x :=
    of_not_not fun h => hb (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hwit : ∀ x ∈ Z, ∃ z ∈ T, ‖x - z‖ ≤ d := by
    intro x hx
    by_contra h
    push Not at h
    apply hbad x hx (hZX hx)
    suffices g : Good R e (fun y : X => (aLJ / ℓ) • (y : Plane)) ⟨x, hZX hx⟩ by
      simpa only [Good, e, min_assoc, min_self] using g
    refine good_of_hexagonal hτ' hR.le (n := k) (Nat.le_ceil _) ht (min_le_right _ _) ?_
    intro y hy
    have hyr : ‖(y : Plane) - x‖ ≤ r := by
      change ‖(aLJ / ℓ) • (y : Plane) - (aLJ / ℓ) • x‖ ≤ _ at hy
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hy
      apply le_of_mul_le_mul_left _ (div_pos ha hℓ)
      exact hy.trans (le_of_eq (by unfold r; field_simp))
    have hclose (z : Plane) (hz : ‖z - (y : Plane)‖ ≤ 13 / 10 * ℓ) : ‖z - x‖ ≤ d :=
      (norm_sub_le_norm_sub_add_norm_sub z (y : Plane) x).trans (by unfold d; linarith)
    have hno (z : Plane) (hz : ‖z - (y : Plane)‖ ≤ 13 / 10 * ℓ) : z ∉ T := by
      intro hz'
      exact (h z hz').not_ge (by rw [norm_sub_rev]; exact hclose z hz)
    have hby : y.1 ∉ B := fun hb =>
      hno _ (by rw [sub_self, norm_zero]; positivity) (Finset.mem_union_left _ hb)
    refine HexS.toHexAt (p := y) hℓ (fine_test S hℓ hc hquad hτ hτ' y.2
      (fun z hz => hnear x hx z (hclose _ hz)) (hsep _ y.2 hby) ?_)
    intro p hp hpy
    exact le_of_not_gt fun hw => hno _ hpy (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hw⟩, rfl⟩))
  have h := cover_count hℓ hd.le (Y := Y) (B := B) (fun _ hx => hXY (hZX hx))
    (fun x hx => hsep x (hZX hx)) hwit
  refine h.trans ((add_le_add hB (mul_le_mul_of_nonneg_right hT (sq_nonneg _))).trans (le_of_eq ?_))
  unfold F
  ring

end LJ.Exp.Static
