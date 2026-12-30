import LJExp.Deformation.Finite.Strain
import LJExp.Deformation.Finite.Cost

/-! # Charging gradients of a deformed retained mean to `strainCost`

On free-free edges the class geometry bounds the squared length error.
All other occupied edges have a fixed end. This argument also covers
null classes: their free means vanish, so no free-free unit edge can occur.
-/

open Finset Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Dictionary Vibration Pinned

variable {N M B R : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {z : c.Space}

namespace Piece

lemma side_of_log (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z)
    (hl : c.l < M) (hB : 8 ≤ B) (hlog : 1 + Real.log B ≤ 3 * Real.log (2*d.L)) :
    1 ≤ d.L := by
  let i : Fin M := ⟨0,Nat.zero_lt_of_lt hl⟩
  have hi := hz.1.2.1 (e i).1 0
  simp only [PiLp.zero_apply,zero_add] at hi
  have hL := hi.1.trans_lt hi.2
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
    (by norm_num; exact_mod_cast hB : (2:ℝ)^3 ≤ B)
  rw [Real.log_pow] at h
  push_cast at h
  have he : Real.log 2 ≤ Real.log (2*d.L) := by linarith
  have ht := (Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) (by positivity)).mp he
  linarith

private lemma free_star (h : Regime d) (hz : z ∈ c.sites d p) {i j : Fin N}
    (hi : i ∉ c.s) (hj : j ∉ c.s) (hne : c.Y d p j - c.Y d p i ≠ 0) :
    Local.Hexagonal p.q (Gen.resc d.ℓ (c.Y d p)) i := by
  have hv : volume (c.sites d p) ≠ 0 := by
    intro h₀
    have he : c.y d p = 0 := by
      simp [Fiber.y,Fiber.law,normal,Measure.restrict_eq_zero.mpr h₀]
    exact hne (by simp [Fiber.Y,he,Fiber.X_apply,hi,hj])
  exact ((c.facts h hv).atMean hz).clean i
    (Labels.center_near (K := fixed c.s) hi (by linarith [p.ok.radius]))

def siteCost (c : Fiber N) (d : Box) (p : Geometry) (i : Fin N) :=
  (if i ∈ c.s then (1:ℝ) else 0) + d.a^2 * Labels.deviation p.q (Gen.resc d.ℓ (c.Y d p)) i ^ 2

lemma site_nonneg (c : Fiber N) (d : Box) (p : Geometry) (i : Fin N) :
    0 ≤ siteCost c d p i := by unfold siteCost; split <;> positivity

lemma site_fixed {i : Fin N} (hi : i ∈ c.s) : 1 ≤ siteCost c d p i := by
  rw [siteCost,ite_eq_left hi]
  exact le_add_of_nonneg_right (by positivity)

lemma total_sites (e : Fin M ≃ c.Survivors d p z) :
    (∑ i, siteCost c d p (e i).1) ≤ (1 + d.a^2) * Comparison.strainCost c d p := by
  have h : (∑ i, siteCost c d p (e i).1) ≤ ∑ i, siteCost c d p i :=
    sum_le_sum_of_injOn (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective).injOn
      (subset_univ _) (fun _ _ => le_rfl) (fun i _ _ => site_nonneg _ _ _ _)
  refine h.trans ?_
  unfold siteCost
  rw [sum_add_distrib,sum_boole,filter_univ_mem,← mul_sum]
  change (c.k:ℝ) + d.a^2 * Labels.strain p.q (Gen.resc d.ℓ (c.Y d p)) ≤ _
  unfold Comparison.strainCost
  linarith only [Labels.strain_nonneg p.q (Gen.resc d.ℓ (c.Y d p)),
    show 0 ≤ d.a^2 * c.k by positivity]

lemma pair_charge (h : Regime d) (hz : z ∈ c.sites d p) {i j : Fin N} (hij : j ≠ i)
    {v : Low.Site} (hv : ‖triPoint 1 v‖ = 1) {u : Plane} (hu : ‖u‖ ≤ 1) (hu' : ‖u‖ ≤ d.ℓ/128)
    (U : Plane ≃ₗᵢ[ℝ] Plane) (hy : c.Y d p j - c.Y d p i = U (triPoint d.ℓ v + u)) :
    axial v u ≤ siteCost c d p i + siteCost c d p j + ‖u‖^2 / 4096 := by
  have hi₀ := site_nonneg c d p i
  have hj₀ := site_nonneg c d p j
  have hn : 0 ≤ ‖u‖^2 / 4096 := by positivity
  by_cases hi : i ∈ c.s
  · linarith only [axial_trivial hv hu, site_fixed (d := d) (p := p) hi,hj₀,hn]
  by_cases hj : j ∈ c.s
  · linarith only [axial_trivial hv hu, site_fixed (d := d) (p := p) hj,hi₀,hn]
  have hne : c.Y d p j - c.Y d p i ≠ 0 := by
    rw [hy]
    intro he
    have he' := U.injective (he.trans (map_zero U).symm)
    have hl := h.spacing
    have e : d.ℓ = ‖u‖ := by
      have h₀ : ‖triPoint d.ℓ v‖ = ‖u‖ := by rw [eq_neg_of_add_eq_zero_left he', norm_neg]
      rwa [Local.triPoint_smul, norm_smul, Real.norm_of_nonneg hl.le, hv, mul_one] at h₀
    linarith
  have hg := free_star h hz hi hj hne
  have hle : d.ℓ ≤ d.a := ell_le h.hn h.hm h.ht.le
  refine (axial_hex hij h.spacing hg hv hu' U hy).trans (add_le_add_left ?_ _)
  refine le_add_of_le_of_nonneg ?_ hj₀
  rw [siteCost,ite_eq_right hi,zero_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.spacing.le hle _) (sq_nonneg _)

end Piece

/-- No bound on the total displacement gradient is required. -/
theorem gradCost_strain (h : Regime d) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) {a : Fin M → Low.Site} (ha : Function.Injective a)
    (hB : 1 ≤ B) (hdiam : ∀ i j, ‖triPoint 1 (a j - a i)‖ ≤ B)
    (hR : 4 ≤ R) (hf : filled R a (retainedIndex hz e))
    (U : Plane ≃ₗᵢ[ℝ] Plane) (u : Fin M → Plane)
    (hp : ∀ i, i ∉ Set.range (retainedIndex hz e) → ‖u i‖ ≤ 1)
    (hs : ∀ i j, ‖triPoint 1 (a j-a i)‖ = 1 → ‖u j-u i‖ ≤ min 1 (d.ℓ/128))
    (hy : ∀ i j, c.Y d p (e i).1 - c.Y d p (e j).1 =
      U (triPoint d.ℓ (a i-a j) + (u i-u j))) :
    gradCost a u ≤ weightSum 3 * 2048 * (1+d.a^2) * Comparison.strainCost c d p := by
  let g := fun i => Piece.siteCost c d p (e i).1
  have hg (i) (hi : i ∉ Set.range (retainedIndex hz e)) : 1 ≤ g i := by
    apply Piece.site_fixed
    by_contra h'
    exact hi ⟨⟨(e i).1,h'⟩,e.injective (Subtype.ext (retained_index_val hz e _))⟩
  have hax (i j) (hv : ‖triPoint 1 (a j-a i)‖ = 1) :
      Piece.axial (a j-a i) (u j-u i) ≤ g i + g j + ‖u j-u i‖^2 / 4096 := by
    have hij : j ≠ i := by
      rintro rfl
      simp [show triPoint 1 0 = 0 by ext k; fin_cases k <;> simp [triPoint]] at hv
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hs i j hv)
    exact Piece.pair_charge h hz ((Subtype.val_injective.comp e.injective).ne hij)
      hv h₁ h₂ U (hy j i)
  refine (Piece.gradCost_budget ha (Piece.fits_period hB hdiam) (Piece.period_large B)
    hR hf hp (fun i => Piece.site_nonneg _ _ _ _) hg hax).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Piece.total_sites e)
    (by norm_num : (0:ℝ) ≤ 2048)) (weightSum_nonneg 3)).trans_eq (by ring)

end LJ.Exp.Deformation
