import LJExp.Six.Measurable
import LJLocal.RegularLat
import LJLocal.GenReg

/-! # Coverage and stars from the particle test at arbitrary spacing -/

open Set
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local
open OAI.SharpPlanar (hexNat)

variable {m n ℓ r D q : ℝ} {S : Config} {x y : Plane}

def reg (ℓ D r : ℝ) (S : Config) (x : Plane) : Prop :=
  ∃ h : x ∈ S.1, Gen.Regular ℓ (D * ℓ) (r * ℓ) (Subtype.val : S.1 → Plane) ⟨x, h⟩

lemma of_no_defect (ha : 0 < Gen.spacing m n) (hl : 0 < ℓ) (hx : x ∈ S.1)
    (h : ¬ Exp.DefectAt m n ℓ (D * Gen.spacing m n) (r * Gen.spacing m n) S x) :
    reg ℓ D r S x := by
  let a := Gen.spacing m n
  have ha' : 0 < a := ha
  have h1 : Gen.Regular a (D * a) (r * a)
      (fun y : S.1 => (a / ℓ) • (y : Plane)) ⟨x, hx⟩ :=
    by_contra fun hn => h ⟨hx, hn⟩
  refine ⟨hx, ?_⟩
  rw [Gen.regular_iff ha'] at h1
  rw [Gen.regular_iff hl]
  have h2 : Gen.resc a (fun y : S.1 => (a / ℓ) • (y : Plane)) = Gen.resc ℓ
      (Subtype.val : S.1 → Plane) := by
    funext y
    simp only [Gen.resc, smul_smul]
    congr 1; field_simp
  rw [h2, show aLJ / a * (D * a) = aLJ / ℓ * (D * ℓ) by field_simp,
    show aLJ / a * (r * a) = aLJ / ℓ * (r * ℓ) by field_simp] at h1
  exact h1

lemma reg.cover (h : reg ℓ D r S x) (hl : 0 < ℓ) (hr : r ≤ 1 / 100)
    (hy : ‖y - x‖ ≤ D * ℓ) : ∃ z, IsClosest ℓ S.1 y z := by
  obtain ⟨hx, Q, π, h1, _⟩ := h
  obtain ⟨p, hp⟩ := Gen.exists_near_unit (ℓ⁻¹ • Q.symm (y - x))
  have e : ‖y - x - Q (triPoint ℓ p)‖ ≤ ℓ * (2 / 3) := by
    have h2 := mul_le_mul_of_nonneg_left hp hl.le
    rw [← Real.norm_of_nonneg hl.le, ← norm_smul, Real.norm_of_nonneg hl.le, smul_sub, smul_inv_smul₀ hl.ne',
      ← Local.triPoint_smul, ← Q.norm_map, map_sub, Q.apply_symm_apply] at h2
    exact h2
  have h2 := norm_sub_norm_le (Q (triPoint ℓ p)) (y-x)
  rw [Q.norm_map, norm_sub_rev (Q _)] at h2
  have h3 : ‖(π p).1 - x - Q (triPoint ℓ p)‖ ≤ r * ℓ :=
    (h1 p (by linarith)).trans (min_le_left _ _)
  apply closest_exists S (π p).2
  rw [show (π p).1 - y = ((π p).1 - x - Q (triPoint ℓ p)) - (y - x - Q (triPoint ℓ p)) by abel]
  exact (norm_sub_le _ _).trans (by linarith [mul_le_mul_of_nonneg_right hr hl.le])

lemma reg.short (h : reg ℓ D r S x) (hl : 0 < ℓ) (hD : 2 ≤ D) (hr : r ≤ 1 / 100)
    (hy : y ∈ S.1) (hne : y ≠ x) (hd : ‖y - x‖ ≤ 3 / 2 * ℓ) :
    ‖y - x‖ ≤ 13 / 10 * ℓ ∧ |‖y - x‖ ^ 2 / ℓ ^ 2 - 1| ≤ 3 * r := by
  obtain ⟨hx, Q, π, h1, h2⟩ := h
  have hD' := mul_le_mul_of_nonneg_right hD hl.le
  have hr' := mul_le_mul_of_nonneg_right hr hl.le
  have near (p) (hp : ‖triPoint ℓ p‖ ≤ D*ℓ + ℓ) :
      |‖(π p).1 - x‖ - ‖triPoint ℓ p‖| ≤ r * ℓ := by
    rw [← Q.norm_map (triPoint ℓ p)]
    exact (abs_norm_sub_norm_le _ _).trans ((h1 _ hp).trans (min_le_left _ _))
  obtain ⟨p, hp, ep⟩ := h2 ⟨y, hy⟩ (show ‖y - x‖ ≤ D * ℓ by linarith)
  obtain ⟨p₀, hp₀, ep₀⟩ := h2 ⟨x, hx⟩ (show ‖x - x‖ ≤ D * ℓ by rw [sub_self, norm_zero]; linarith)
  have h0 : p₀ = 0 := by
    by_contra hne'
    have h3 := near p₀ hp₀
    rw [ep₀, sub_self, norm_zero, zero_sub, abs_neg, abs_norm] at h3
    linarith [Local.norm_triPoint_ge hl ⟨p₀, hne'⟩]
  have hnp : p ≠ 0 := by
    intro he
    have e : (⟨y, hy⟩ : S.1) = ⟨x, hx⟩ := by rw [← ep, ← ep₀, h0, he]
    exact hne (congrArg Subtype.val e)
  have h3 := near p hp
  rw [ep] at h3
  change |‖y - x‖ - ‖triPoint ℓ p‖| ≤ r * ℓ at h3
  have h4 : ‖triPoint ℓ p‖ ≤ 8 / 5 * ℓ := by linarith [(abs_le.mp h3).1]
  have h5 : (hexNat p : ℝ) < 3 := by
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rw [norm_triPoint_sq, mul_pow] at h6
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ℓ)
    linarith [sq_pos_of_pos hl]
  have he : hexNat p = 1 := by
    have hn : hexNat p < 3 := by exact_mod_cast h5
    have hne2 : hexNat p ≠ 2 := fun e => by
      have h' := OAI.SharpPlanar.hexNat_residue p
      rw [e] at h'; exact absurd h' (by decide)
    have := OAI.SharpPlanar.hexNat_pos hnp
    omega
  have h6 : ‖triPoint ℓ p‖ = ℓ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hl.le).mp
    rw [norm_triPoint_sq, he, Nat.cast_one, mul_one]
  rw [h6] at h3
  have h7 : ‖y - x‖ ≤ 13 / 10 * ℓ := by linarith [(abs_le.mp h3).2]
  refine ⟨h7, ?_⟩
  rw [div_sub_one (by positivity : ℓ ^ 2 ≠ 0), sq_sub_sq, abs_div, abs_of_pos
    (by positivity : 0 < ℓ ^ 2), div_le_iff₀ (by positivity), abs_mul,
    abs_of_pos (by positivity : 0 < ‖y - x‖ + ℓ), mul_comm (‖y - x‖ + ℓ)]
  calc
    _ ≤ r * ℓ * (3 * ℓ) := mul_le_mul h3 (by linarith) (by positivity) ((abs_nonneg _).trans h3)
    _ = _ := by ring

lemma reg.hex (h : reg ℓ D r S x) (hl : 0 < ℓ) (hD : 2 ≤ D) (hr : r ≤ 1 / 201) :
    Exp.HexAt ℓ (1 / 50) S.1 x := by
  obtain ⟨hx, h⟩ := h
  have hg := (Gen.regular_iff hl _ _ _ _).mp h
  have ha := aLJ_pos
  have hc : 0 < aLJ / ℓ := by positivity
  obtain ⟨ν, hν⟩ := hexagonal_of_good (by
    rw [mul_left_comm, div_mul_cancel₀ _ hl.ne']
    nlinarith : 1.3 * aLJ ≤ aLJ / ℓ * (D * ℓ)) (by
    rw [mul_left_comm, div_mul_cancel₀ _ hl.ne']
    nlinarith : aLJ / ℓ * (r * ℓ) ≤ aLJ / 201) hg
  let u := Gen.resc ℓ (Subtype.val : S.1 → Plane)
  let i : S.1 := ⟨x, hx⟩
  have ne (a b : S.1) : ‖u a - u b‖ = aLJ / ℓ * ‖a.1 - b.1‖ := by
    unfold u Gen.resc
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  have le (a b : S.1) : ‖u a - u b‖ ≤ 13 / 10 * aLJ ↔ ‖a.1 - b.1‖ ≤ 13 / 10 * ℓ := by
    rw [ne, show 13 / 10 * aLJ = (aLJ / ℓ) * (13 / 10 * ℓ) by field_simp,
      mul_le_mul_iff_right₀ hc]
  have sq (a b : S.1) (h' : |‖u a - u b‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2) :
      |‖a.1 - b.1‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 := by
    rw [ne, mul_pow, div_pow] at h'
    apply le_of_mul_le_mul_right _ (show 0 < aLJ ^ 2 by positivity)
    rw [← abs_of_pos (show 0 < aLJ ^ 2 by positivity), ← abs_mul, abs_of_pos (by positivity : 0 < aLJ ^ 2)]
    convert h' using 2
    ring
  refine ⟨hx, fun k => (ν k).1, Subtype.val_injective.comp hν.injective', ?_,
    fun k => sq _ i (hν.len k), fun k => sq _ _ (hν.side k), fun k => ?_⟩
  · ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨(ν k).2, fun e => hν.ne k (Subtype.ext e), (le (ν k) i).mp ?_⟩
      exact (hν.norm_le le_rfl k).trans (by linarith)
    · rintro ⟨hy, hne, hd⟩
      obtain ⟨k, hk⟩ := hν.cover ⟨y, hy⟩ (fun e => hne (congrArg Subtype.val e))
        ((le ⟨y, hy⟩ i).mpr hd)
      exact ⟨k, congrArg Subtype.val hk⟩
  · have he := hν.ccw k
    unfold Gen.resc at he
    rw [← smul_sub, ← smul_sub, Low.cross_smul] at he
    exact pos_of_mul_pos_right he (by positivity)

/-- The gap up to 1.5 ensures that particles read at adjacent probes either
coincide or are neighbours, even at the full cutoff radius 0.7. -/
def Clean (ℓ q : ℝ) (S : Config) (z : Plane) : Prop :=
  ∃ x, IsClosest ℓ S.1 z x ∧ Exp.HexAt ℓ q S.1 x ∧
    ∀ y ∈ S.1, ‖y - x‖ ≤ 3 / 2 * ℓ → ‖y - x‖ ≤ 13 / 10 * ℓ

theorem clean_of_reg (hl : 0 < ℓ) (hD : 2 ≤ D) (hr : r ≤ 1 / 201) (hq : 3 * r ≤ q)
    {z : Plane} (hit : ∃ x, reg ℓ D r S x ∧ ‖z - x‖ ≤ D * ℓ)
    (all : ∀ x ∈ S.1, ‖x - z‖ ≤ 3 * ℓ → reg ℓ D r S x) : Clean ℓ q S z := by
  obtain ⟨a, ha, had⟩ := hit
  obtain ⟨b, hb⟩ := ha.cover hl (by linarith) had
  have h := all b hb.1 (by linarith [hb.2.1])
  have hshort {y : Plane} := h.short (y := y) hl hD (by linarith)
  obtain ⟨_, v, hi, hv, _, hs, hc⟩ := h.hex hl hD hr
  have hmem (k) : v k ∈ nbrs ℓ S.1 b := hv ▸ mem_range_self k
  refine ⟨b, hb, ⟨hb.1, v, hi, hv, fun k => ?_, fun k => ?_, hc⟩, fun y hy hd => ?_⟩
  · exact (hshort (hmem k).1 (hmem k).2.1 (by linarith [(hmem k).2.2])).2.trans hq
  · have hk := all (v k) (hmem k).1 (by
      linarith [norm_sub_le_norm_sub_add_norm_sub (v k) b z, (hmem k).2.2, hb.2.1])
    have hne : v (k + 1) ≠ v k := hi.ne ((by decide : ∀ i : Fin 6, i + 1 ≠ i) k)
    refine (hk.short hl hD (by linarith) (hmem (k+1)).1 hne ?_).2.trans hq
    have h1 := (abs_le.mp (hs k)).2
    have h2 : ‖v (k + 1) - v k‖ ^ 2 / ℓ ^ 2 ≤ 51 / 50 := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    exact le_of_sq_le_sq (by rw [mul_pow]; linarith [sq_nonneg ℓ]) (by positivity)
  · by_cases e : y = b
    · rw [e, sub_self, norm_zero]; positivity
    · exact (hshort hy e hd).1

end LJ.Exp.Six
