import LJExp.Comparison.Vibration
import LJExp.Faces.Main

/-!
# The area term for the retained vibrational integral

At the choice of spacing made by `match_density`, the normalized area is
at most the total particle number. Hence an upper estimate with a bounded
nonnegative coefficient of `area - l` implies the required estimate with
no area term. Only the number of fixed particles is charged.
-/

open Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ Dictionary

variable {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N}

def keptArea (c : Fiber N) (d : Box) (p : Geometry) (z : c.Space) :=
  Faces.trimmedArea d.ℓ p.τ₀ p.q (fixed c.s) (c.X z) (c.Y d p)

def keptStrain (c : Fiber N) (d : Box) (p : Geometry) (z : c.Space) :=
  Labels.strain p.q (Gen.resc d.ℓ
    (Labels.restrictTo p.τ₀ (Gen.resc d.ℓ (c.X z)) (c.Y d p)))

lemma matched_area (h : Regime d) (f : c.Facts d p)
    (hN : rT d.m d.n d.t = densityBox d.m d.n d.L N) {z : c.Space}
    (hz : z ∈ c.sites d p) :
    keptArea c d p z - c.l ≤ c.k ∧
      c.k + keptStrain c d p z ≤ 2 * strainCost c d p := by
  have hL := zero_le_one.trans h.side
  have hY : Labels.Square 1 d.L (c.Y d p) := by
    refine ⟨WithLp.toLp 2 (fun _ => d.L/2), LinearIsometryEquiv.refl ℝ Plane, ?_⟩
    intro i j
    change |c.Y d p i j - d.L/2| ≤ 1*d.L/2
    rw [abs_le]
    constructor <;> linarith [(f.square i j).1, (f.square i j).2]
  have hk : fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) :=
    Labels.Labelled.border_eq hz.2
  obtain ⟨_,_,_,hA,_,hS⟩ := Faces.trimmed_comparison p.ok (f.atMean hz) h.spacing hk hL hY
  have hr : rT d.m d.n d.t * d.L^2 ≤ N := by
    refine (mul_le_mul_of_nonneg_left (area_lower hL d.m d.n)
      (rT_pos h.hn h.hm (zero_lt_one.trans h.ht)).le).trans_eq ?_
    rw [hN, densityBox, div_mul_cancel₀ _ (area_pos hL d.m d.n).ne']
  have hfail : Labels.failures p.τ₀ (Gen.resc d.ℓ (c.X z)) ≤ c.k := by
    rw [Fiber.k, Labels.failures, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    let g := fun i : {i // ¬ Local.Hexagonal p.τ₀ (Gen.resc d.ℓ (c.X z)) i} =>
      (⟨i.1, by_contra fun hi => i.2 (Labels.free_kept p.ok hk hi)⟩ : Subtype (fixed c.s))
    exact Nat.card_le_card_of_injective g (fun _ _ he =>
      Subtype.ext (congrArg (fun j : Subtype (fixed c.s) => j.val) he))
  have hq : 0 ≤ p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
  have hq' : 39 * p.q ^ 2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ hq p.ok.test 2]
  have h₁ := mul_le_mul hq' (Nat.cast_le.mpr hfail) (Nat.cast_nonneg _) zero_le_one
  constructor
  · have h₂ : keptArea c d p z ≤ N := hA.trans hr
    linarith only [h₂, show (c.k:ℝ)+c.l=N by exact_mod_cast c.counts]
  · unfold keptStrain strainCost
    linarith only [hS,h₁,Labels.strain_nonneg p.q (Gen.resc d.ℓ (c.Y d p))]

theorem vibrations_of_area {χ : ℝ → ℝ} {κ J D σ : ℝ} (h : Regime d) (f : c.Facts d p)
    (hN : rT d.m d.n d.t = densityBox d.m d.n d.L N)
    (hs : 0 ≤ σ) (hs' : σ ≤ J) {z : c.Space} (hz : z ∈ c.sites d p)
    {M : ℕ} (e : Fin M ≃ c.Survivors d p z)
    (hv : ∀ η : ℝ, 0 < η → ∃ B, c.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
      ENNReal.ofReal (Real.exp (c.l * fBeta d.m d.n χ κ d.β d.ℓ + σ * (keptArea c d p z - c.l) +
        J * Real.log (2*d.L) * (c.k + keptStrain c d p z) + D + η))) :
    Vibrations d p χ κ (4*J) D c := by
  obtain ⟨hA,hS⟩ := matched_area h f hN hz
  have hJ := hs.trans hs'
  have hlog : 1/2 ≤ Real.log (2*d.L) := by
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h₁
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2*d.L by linarith [h.side])]
  have hc : (c.k : ℝ) ≤ strainCost c d p :=
    le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have h₁ := (mul_le_mul_of_nonneg_left hA hs).trans
    (mul_le_mul hs' hc (Nat.cast_nonneg _) hJ)
  have h₂ := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg hJ ((Nat.cast_nonneg _).trans hc))
  have h₃ := mul_le_mul_of_nonneg_left hS (mul_nonneg hJ (by linarith))
  refine ⟨z,hz,M,e,?_⟩
  intro η hη
  obtain ⟨B,hB⟩ := hv _ hη
  exact ⟨B,hB.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (by linarith only [h₁,h₂,h₃])))⟩

end LJ.Exp.Comparison
