import LJExp.Transport.Torus
import LJLocal.GibbsConf

/-! # The region where the torus energy agrees with the uncut energy -/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Transport
open LJ LJ.Local

variable {M : ℕ} [NeZero M] {ℓ β κ r : ℝ}

def axis (b : Bool) : Torus M := if b then (1,0) else (0,1)

def goodSet (M : ℕ) [NeZero M] (r : ℝ) : Set (Torus M → Plane) :=
  {x | ∀ i b, ‖x (i + axis b) - x i‖ ≤ r}

lemma measurable_goodSet (M : ℕ) [NeZero M] (r : ℝ) : MeasurableSet (goodSet M r) := by
  simp only [goodSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun b => measurableSet_le
    ((measurable_pi_apply (i + axis b)).sub (measurable_pi_apply i)).norm measurable_const

omit [NeZero M] in
private lemma along {x : Torus M → Plane} {a : Torus M}
    (h : ∀ i, ‖x (i + a) - x i‖ ≤ r) (i : Torus M) (k : ℤ) :
    ‖x (i + k • a) - x i‖ ≤ |(k : ℝ)| * r := by
  have key (j : Torus M) (l : ℕ) : ‖x (j + l • a) - x j‖ ≤ (l : ℝ) * r := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (x (j + l • a)) _).trans ?_
      rw [add_comm ((l : ℝ) * r)]
      exact add_le_add (h _) ih
  rcases le_total 0 k with hk | hk
  · lift k to ℕ using hk
    simpa using key i k
  · obtain ⟨l, hl⟩ : ∃ l : ℕ, -(l : ℤ) = k := ⟨(-k).toNat, by omega⟩
    subst k
    rw [neg_smul, natCast_zsmul, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _), norm_sub_rev]
    simpa using key (i + -(l • a)) l

lemma long_bond {x : Torus M → Plane} (hx : x ∈ goodSet M r) (hr : 0 ≤ r)
    (i : Torus M) (v : ℤ × ℤ) :
    ‖x (i + ((v.1 : ZMod M), (v.2 : ZMod M))) - x i‖ ≤
      2 * ‖triPoint 1 v‖ * r := by
  have h1 := along (a := axis true) (fun j => hx j true) i v.1
  have h2 := along (a := axis false) (fun j => hx j false) (i + v.1 • axis true) v.2
  have he : i + ((v.1 : ZMod M), (v.2 : ZMod M)) =
      i + v.1 • axis true + v.2 • axis false := by
    ext <;> simp [axis, zsmul_eq_mul]
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x (i + v.1 • axis true)) _).trans
    ((add_le_add h2 h1).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_triPoint_sq, hexNat_cast]
  have h := neg_abs_le ((v.1 : ℝ) * v.2)
  rw [abs_mul] at h
  nlinarith [sq_abs (v.1 : ℝ), sq_abs (v.2 : ℝ),
    sq_nonneg (|(v.1 : ℝ)| - |(v.2 : ℝ)|)]

def exactBond (m n β : ℝ) (z d : Plane) :=
  β * (Gen.V m n ‖z + (√β)⁻¹ • d‖ - Gen.V m n ‖z‖) -
    √β * deriv (fun s : ℝ => Gen.V m n ‖z + s • d‖) 0

lemma bond_eq {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hκ : 0 < κ) (hβ : 0 < β)
    (hl : 0 < ℓ) (m n : ℝ) {x : Torus M → Plane}
    (hx : x ∈ goodSet M (κ * √β * ℓ / 2)) (i : Torus M) {v : ℤ × ℤ} (hv : v ≠ 0) :
    let d := x (i + ((v.1 : ZMod M), (v.2 : ZMod M))) - x i
    Wz m n χ κ β (triPoint ℓ v) d = exactBond m n β (triPoint ℓ v) d := by
  intro d
  have hz := hl.trans_le (Low.norm_triPoint_pos hl hv)
  have h1 := long_bond hx (by positivity) i v
  have h2 : ‖d‖ / (κ * √β * ‖triPoint ℓ v‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine h1.trans (le_of_eq ?_)
    rw [norm_triPoint zero_le_one, norm_triPoint hl.le]; ring
  rw [Wz, hχ.one _ (by positivity) h2, one_mul, exactBond]
  ring

/-- The restricted integral is independent of the shape of the cutoff. -/
theorem exact_region {χ χ' : ℝ → ℝ} (hχ : IsCutoff χ) (hχ' : IsCutoff χ')
    (hκ : 0 < κ) (hβ : 0 < β) (hl : 0 < ℓ) (m n h : ℝ)
    {x : Torus M → Plane} (hx : x ∈ goodSet M (κ * √β * ℓ / 2)) :
    torusK m n χ κ β ℓ h x = torusK m n χ' κ β ℓ h x := by
  unfold torusK Kper
  apply congrArg (fun z : ℝ => 1 / 2 * z + h ^ 2 * (∑ i, ‖x i‖ ^ 2) / 2)
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun v => ?_
  exact (bond_eq hχ hκ hβ hl m n hx i v.2.1).trans (bond_eq hχ' hκ hβ hl m n hx i v.2.1).symm

end LJ.Exp.Transport
