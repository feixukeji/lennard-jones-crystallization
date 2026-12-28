import LJExp.Trial.Tail

/-! # The padded parallelogram and its translates -/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low Vibration

variable {M : ℕ} [NeZero M] {β ℓ s R : ℝ}

/-- In the unit triangular basis, all sites lie between `0` and `s = M ℓ`.
Padding each face by `4R` accommodates Euclidean displacements up to `2R`. -/
def patch (s R : ℝ) : Set Plane :=
  {x | Low.c1 1 x ∈ Icc (-4*R) (s+4*R) ∧ Low.c2 1 x ∈ Icc (-4*R) (s+4*R)}

def pitch (s R : ℝ) := s + 10 * R

lemma pitch_pos (hs : 0 < s) (hR : 1 ≤ R) : 0 < pitch s R := by unfold pitch; linarith

lemma measurable_patch (s R : ℝ) : MeasurableSet (patch s R) :=
  (Low.measurable_c1 1 measurableSet_Icc).inter (Low.measurable_c2 1 measurableSet_Icc)

private lemma coord_bounds (x : Plane) :
    |Low.c1 1 x| ≤ 2 * ‖x‖ ∧ |Low.c2 1 x| ≤ 2 * ‖x‖ := by
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow, norm_sq_cell one_pos, sq_abs] <;>
    nlinarith [sq_nonneg (Low.c1 1 x + Low.c2 1 x)]

private lemma coord_sub (x y : Plane) :
    Low.c1 1 (x-y) = Low.c1 1 x - Low.c1 1 y ∧
    Low.c2 1 (x-y) = Low.c2 1 x - Low.c2 1 y := by
  simp only [Low.c1, Low.c2, PiLp.sub_apply]; constructor <;> ring

private lemma coord_tri (s : ℝ) (p : Site) :
    Low.c1 1 (triPoint s p) = s * p.1 ∧ Low.c2 1 (triPoint s p) = s * p.2 := by
  have : √3 ≠ 0 := by positivity
  simp [Low.c1, Low.c2, triPoint]
  constructor <;> field_simp
  ring

lemma move_mem (hb : 1 ≤ β) (hl : 0 < ℓ) {u : Tor M → Plane}
    (hu : u ∈ small M R) (i : Tor M) : move β ℓ u i ∈ patch (M * ℓ) R := by
  let x := move β ℓ u i
  have h₁ : ‖x - triPoint ℓ (site i)‖ ≤ 2 * R := by
    have h₂ : 1 ≤ √β := Real.one_le_sqrt.mpr hb
    unfold x
    rw [move, Pi.add_apply, ref, add_sub_cancel_left, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₂)).trans (hu i)
  obtain ⟨h₂,h₃⟩ := coord_bounds (x - triPoint ℓ (site i))
  rw [(coord_sub _ _).1, (coord_tri _ _).1] at h₂
  rw [(coord_sub _ _).2, (coord_tri _ _).2] at h₃
  have h (j : ZMod M) (z : ℝ) (hz : |z - ℓ * ((j.val : ℤ) : ℝ)| ≤
      2 * ‖x - triPoint ℓ (site i)‖) : z ∈ Icc (-4*R) (M*ℓ + 4*R) := by
    have he : (j.val : ℝ) < M := by exact_mod_cast j.val_lt
    push_cast at hz
    have := mul_lt_mul_of_pos_left he hl
    obtain ⟨ha,hb'⟩ := abs_le.mp hz
    constructor <;> linarith [show 0 ≤ ℓ * j.val by positivity]
  exact ⟨h i.1 _ h₂, h i.2 _ h₃⟩

lemma norm_patch (hs : 0 < s) (hR : 1 ≤ R) {x : Plane} (hx : x ∈ patch s R) :
    ‖x‖ ≤ 2 * pitch s R := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hx
  have hp := pitch_pos hs hR
  have h (a : ℝ) (h₁ : -4*R ≤ a) (h₂ : a ≤ s+4*R) : a ^ 2 ≤ pitch s R ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by unfold pitch; constructor <;> linarith)) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_cell one_pos, mul_pow]
  nlinarith [h _ ha hb, h _ hc hd, sq_nonneg (Low.c1 1 x - Low.c2 1 x)]

private lemma separated_axis (hs : 0 < s) (hR : 1 ≤ R) {a b : ℤ} (hab : a ≠ b)
    {x y : ℝ} (hx : x - pitch s R * a ∈ Icc (-4*R) (s+4*R))
    (hy : y - pitch s R * b ∈ Icc (-4*R) (s+4*R)) :
    2 ≤ |x-y| := by
  have hp := pitch_pos hs hR
  rcases lt_or_gt_of_ne hab with h | h
  · have h₁ : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
    unfold pitch at *
    exact le_trans (by linarith [hx.2, hy.1]) (neg_le_abs _)
  · have h₁ : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
    unfold pitch at *
    exact le_trans (by linarith [hx.1, hy.2]) (le_abs_self _)

lemma patch_gap (hs : 0 < s) (hR : 1 ≤ R) {p q : Site} (hpq : p ≠ q)
    {x y : Plane} (hx : x - triPoint (pitch s R) p ∈ patch s R)
    (hy : y - triPoint (pitch s R) q ∈ patch s R) : 1 ≤ ‖x-y‖ := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  obtain ⟨h₁,h₂⟩ := coord_bounds (x-y)
  simp only [(coord_sub _ _).1, (coord_sub _ _).2, (coord_tri _ _).1, (coord_tri _ _).2]
    at hx₁ hx₂ hy₁ hy₂ h₁ h₂
  by_cases h : p.1 = q.1
  · have he : p.2 ≠ q.2 := fun e => hpq (Prod.ext h e)
    linarith [separated_axis hs hR he hx₂ hy₂]
  · linarith [separated_axis hs hR h hx₁ hy₁]

end LJ.Exp.Trial
