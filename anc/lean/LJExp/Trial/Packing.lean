import LJExp.Trial.Cell
import LJExp.PressureSize.Main

/-! # Packing copies of a trial block into a square

Use every triangular cell meeting the square. The free corridors have width
at least one, so inter-block interactions only improve the lower bound.
The common translation and the extra width `8 * pitch` disappear in the
thermodynamic limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low LJ.LowStatement

variable {m n β μ s R L d A : ℝ}

private lemma cover_square (hd : 0 < d) (hL : 0 ≤ L) :
    ∃ S : Finset Site, L ^ 2 ≤ S.card * (√3 / 2 * d ^ 2) ∧
      ∀ p ∈ S, ∃ z ∈ squareBox L, ‖triPoint d p - z‖ ≤ 2*d := by
  have h : {p : Site | ∃ z ∈ squareBox L, ‖triPoint d p - z‖ ≤ 2*d}.Finite := by
    refine (Local.finite_lattice hd
      ((isCompact_squareBox L).isBounded.cthickening (δ := 2*d)) 0).subset ?_
    rintro p ⟨z, hz, h₁⟩
    change triPoint d p + 0 ∈ Metric.cthickening (2*d) (squareBox L)
    rw [add_zero]
    exact Metric.mem_cthickening_of_dist_le _ z _ _ hz (by rwa [dist_eq_norm])
  refine ⟨h.toFinset, ?_, fun p hp => h.mem_toFinset.mp hp⟩
  have hsub : squareBox L ⊆ fUn d h.toFinset := by
    intro z hz
    let p : Site := (⌊(z 0 - z 1 / √3) / d⌋, ⌊z 1 / (√3 / 2 * d)⌋)
    have h₁ : z - triPoint d p ∈ Local.fdom d := (Local.mem_fdom_iff hd z p).mpr rfl
    refine mem_iUnion₂.mpr ⟨p, h.mem_toFinset.mpr ⟨z,hz,?_⟩,h₁⟩
    rw [norm_sub_rev]
    exact fdom_norm hd h₁
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← volume_fUn hd, ← volume_squareBox hL]
  exact measure_mono hsub

private lemma translate_partition (m n β μ : ℝ) (D : Set Plane) (t : Plane) :
    cI ((· + t) ⁻¹' D) (gW m n β μ) = cI D (gW m n β μ) := by
  refine cI_translate _ _ fun κ _ x => ?_
  have he : im (fun i => x i + t) = (im x).image (· + t) := by
    unfold im; rw [Finset.image_image]; rfl
  have hinj : Function.Injective (· + t) := add_left_injective _
  rw [gW, gW, he, Finset.card_image_of_injective _ hinj]
  unfold EF
  rw [Finset.sum_image fun a _ b _ h => hinj h]
  simp_rw [Finset.sum_image fun a _ b _ h => hinj h, add_sub_add_right_eq_sub]

private lemma patch_product (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ)
    (hs : 0 < s) (hR : 1 ≤ R) (S : Finset Site) :
    cI (patch s R) (gW m n β μ) ^ S.card ≤
      cI (⋃ p ∈ S, {x | x - triPoint (pitch s R) p ∈ patch s R}) (gW m n β μ) := by
  let D := fun p => {x | x - triPoint (pitch s R) p ∈ patch s R}
  have hd (p) : MeasurableSet (D p) := (measurable_id.sub_const _) (measurable_patch _ _)
  have h := cI_prod_ge S (D := D) (fun p _ => hd p)
    (fun _ _ _ _ hp => Set.disjoint_left.mpr fun x hx hy => by
      have he := patch_gap hs hR hp hx hy
      rw [sub_self, norm_zero] at he; linarith)
    (gW_empty m n β μ) (gW_meas m n β μ) fun a _ J _ ha X X' hX hX' =>
      gW_union hn hm hb μ fun x hx y hy => by
        obtain ⟨q, hq, hy'⟩ := mem_iUnion₂.mp (hX' hy)
        exact patch_gap hs hR (show a ≠ q from fun h => ha (h ▸ hq)) (hX hx) hy'
  have he (p) : cI (D p) (gW m n β μ) = cI (patch s R) (gW m n β μ) :=
    translate_partition _ _ _ _ _ (-triPoint (pitch s R) p)
  simp only [he, Finset.prod_const] at h
  exact h

/-- Finite-square inequality in logarithmic form, for every nonnegative side. -/
theorem pack_square (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hs : 0 < s) (hR : 1 ≤ R)
    (hA : ENNReal.ofReal (Real.exp A) ≤ cI (patch s R) (gW m n β μ)) (hL : 0 ≤ L) :
    A * L ^ 2 ≤ lX m n β μ (L + 8 * pitch s R) * (√3 / 2 * pitch s R ^ 2) := by
  let d := pitch s R
  have hd := pitch_pos hs hR
  have hc : 0 ≤ √3 / 2 * d ^ 2 := by positivity
  rcases le_total A 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans
      (mul_nonneg (lX_nonneg hn hm hb μ _) hc)
  obtain ⟨S, hS, hz⟩ := cover_square hd hL
  let t : Plane := !₂[4*d, 4*d]
  have hsub : (⋃ p ∈ S, {x | x - triPoint d p ∈ patch s R}) ⊆
      (· + t) ⁻¹' squareBox (L + 8*d) := by
    refine iUnion₂_subset fun p hp x hx j => ?_
    obtain ⟨z,hz',hz''⟩ := hz p hp
    have he : ‖x-z‖ ≤ 4*d := (norm_sub_le_norm_sub_add_norm_sub x (triPoint d p) z).trans
      ((add_le_add (norm_patch hs hR hx) hz'').trans_eq (by unfold d; ring))
    have hj := abs_le.mp ((Local.abs_coord_le _ j).trans he)
    have ht : t j = 4*d := by fin_cases j <;> simp [t]
    change (x+t) j ∈ Icc (0 : ℝ) (L+8*d)
    rw [PiLp.add_apply, ht]
    rw [PiLp.sub_apply] at hj
    constructor <;> linarith [(hz' j).1, (hz' j).2]
  have h₁ := (pow_le_pow_left' hA S.card).trans
    ((patch_product hn hm hb μ hs hR S).trans (cI_mono_set hsub _))
  rw [translate_partition, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
    ENNReal.ofReal_le_iff_le_toReal (sqX_ne_top hn hm hb μ _)] at h₁
  have h₂ := Real.log_le_log (Real.exp_pos _) h₁
  rw [Real.log_exp] at h₂
  exact (mul_le_mul_of_nonneg_left hS h).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right h₂ hc))

theorem patch_pressure (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hs : 0 < s) (hR : 1 ≤ R)
    (hA : ENNReal.ofReal (Real.exp A) ≤ cI (patch s R) (gW m n β μ)) :
    A ≤ β * pressure m n β μ * (√3 / 2 * pitch s R ^ 2) := by
  refine ge_of_tendsto ((Subgrad.pressure_shift hn hm hb μ (-(8 * pitch s R))).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [sub_neg_eq_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact pack_square hn hm hb hs hR hA hL.le

end LJ.Exp.Trial
