import LJExp.UniformExpansion

/-!
# A uniform comparison with the optimal spacing

For a fixed finite set in scaled coordinates, the grand potential
divided by `t` is affine in `s`. Compare `s` with `1` and `2s-1`.
The second endpoint only needs a lower bound up to `o(area)`.
-/

open Filter Set
noncomputable section
namespace LJ.Exp.Rescale
open LJ LJ.Low LJ.LowStatement

variable {m n s t R ε L : ℝ}

def grand (m n s L : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  (Gen.energy m n (ratio m n s • x) - muT m n (stretch m n s) * N +
    pT m n (stretch m n s) * (ratio m n s * L) ^ 2) / stretch m n s

lemma grand_eq (hn : 2 < n) (hm : n < m) (hs : 0 < s) (L : ℝ)
    {N : ℕ} (x : Fin N → Plane) :
    grand m n s L x =
      affineEnergy m n s x -
        |Gen.e m n| * (n * (1 + m / 2) * s - m * (1 + n / 2)) / (m - n) * N +
        rT m n 1 * affine m n s * L ^ 2 := by
  have hg : affine m n s = gT m n (stretch m n s) / stretch m n s := (g_scaled hn hm hs).symm
  rw [grand, ← energy_scaled hn hm hs, ← mu_scaled hn hm hs, pT, hg, ← r_scaled hn hs m]
  ring

lemma midpoint (hn : 2 < n) (hm : n < m) (hs : 1 < s) (L : ℝ)
    {N : ℕ} (x : Fin N → Plane) :
    2 * grand m n s L x = Gen.excess m n x + grand m n (2 * s - 1) L x := by
  have h1 : grand m n 1 L x = Gen.excess m n x := by
    have hg : gT m n 1 = 0 := by rw [gT_eq hn hm one_pos, Real.one_rpow]; ring
    simp only [grand, stretch, ratio, Real.one_rpow, one_smul, muT_one hn hm,
      pT, hg, zero_mul, add_zero, div_one, Gen.excess, mul_comm]
  have h2 : 2 * affineEnergy m n s x =
      affineEnergy m n 1 x + affineEnergy m n (2 * s - 1) x := by
    unfold affineEnergy
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← h1, grand_eq hn hm (zero_lt_one.trans hs), grand_eq hn hm one_pos,
    grand_eq hn hm (show 0 < 2 * s - 1 by linarith)]
  unfold affine
  simp only [div_eq_mul_inv]
  linarith only [h2]

lemma square_floor (hn : 2 < n) (hm : n < m) (ht : 1 < t)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ L : ℝ in atTop,
    ∀ {N : ℕ} (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ squareBox L) →
      -η * L ^ 2 ≤ Gen.energy m n x - muT m n t * N + pT m n t * L ^ 2 := by
  obtain ⟨_, _, _, h⟩ := square_energy hn hm ht.le
  filter_upwards [h η hη] with L hL N x hi hx
  obtain ⟨δ, hA, hB⟩ := hL
  have hs : (im x : Set Plane) ⊆ squareBox L := by
    intro y hy
    obtain ⟨i, rfl⟩ := mem_im.mp hy
    exact hx i
  obtain ⟨Y, -, hY⟩ := hA _ hs
  have h1 := hB _ hs
  rw [EF_im hn hm hi, card_im hi, Fintype.card_fin] at h1
  linarith [hY.nonneg]

private lemma scale_box {r : ℝ} (hr : 0 < r) {z : Plane} (hz : z ∈ squareBox L) :
    r • z ∈ squareBox (r * L) := by
  intro i
  exact ⟨mul_nonneg hr.le (hz i).1, mul_le_mul_of_nonneg_left (hz i).2 hr.le⟩

/-- `t` is fixed when sending the side length to infinity. The coefficient
in front of the excess is the same for every `t > 1`. -/
theorem compressed_excess (hn : 2 < n) (hm : n < m) (ht : 1 < t)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ L : ℝ in atTop,
    ∀ {N : ℕ} (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ squareBox L) →
      Gen.excess m n ((Gen.spacing m n / ell m n t) • x) ≤
      2 * (Gen.energy m n x - muT m n t * N + (pT m n t + η) * L ^ 2) := by
  let s := coord m n t
  let u := 2 * s - 1
  have hs : 1 < s := coord_gt hn hm ht
  have hu : 1 < u := by unfold u; linarith
  have ht0 := zero_lt_one.trans ht
  have hst : stretch m n s = t := stretch_coord hn hm ht0
  have hsu := stretch_gt hn hm hu
  have hsu0 := zero_lt_one.trans hsu
  have hr := ratio_pos m n (zero_lt_one.trans hs)
  have hr' := ratio_pos m n (zero_lt_one.trans hu)
  let q := Gen.spacing m n / ell m n t
  have ha := Gen.spacing_pos hn hm
  have hq : 0 < q := div_pos ha (ell_pos hn hm ht0)
  have hq' : ratio m n s * q = 1 := by
    rw [ratio_eq hn (zero_lt_one.trans hs), hst]
    unfold q ell
    field_simp
  let r := ratio m n u * q
  have hr0 : 0 < r := mul_pos hr' hq
  have hlim : Tendsto (fun L : ℝ => r * L) atTop atTop := tendsto_id.const_mul_atTop hr0
  have hη' : 0 < η * stretch m n u / (t * r ^ 2) := by positivity
  filter_upwards [hlim.eventually (square_floor hn hm hsu hη')] with L hL N x hi hx
  have hir : Function.Injective (r • x) := (smul_right_injective Plane hr0.ne').comp hi
  have hlow := hL (r • x) hir fun i => scale_box hr0 (hx i)
  have h1 : -(η * L ^ 2) / t ≤ grand m n u (q * L) (q • x) := by
    rw [grand, smul_smul, ← mul_assoc (ratio m n u), le_div_iff₀ hsu0]
    refine le_trans (le_of_eq ?_) hlow
    field_simp
  have h2 : grand m n s (q * L) (q • x) =
      (Gen.energy m n x - muT m n t * N + pT m n t * L ^ 2) / t := by
    rw [grand, hst, smul_smul, ← mul_assoc (ratio m n s), hq', one_smul, one_mul]
  have h3 : 2 * grand m n s (q * L) (q • x) =
      Gen.excess m n (q • x) + grand m n u (q * L) (q • x) :=
    midpoint hn hm hs _ _
  rw [h2] at h3
  have h4 : 0 ≤ Gen.excess m n (q • x) := by
    cases N with
    | zero => simp [Gen.excess, Gen.energy]
    | succ N => exact (Gen.excess_pos hn hm (Nat.succ_pos _) ((smul_right_injective Plane hq.ne').comp hi)).le
  have h5 : Gen.excess m n (q • x) ≤
      (2 * (Gen.energy m n x - muT m n t * N + pT m n t * L ^ 2) + η * L ^ 2) / t := by
    rw [add_div, mul_div_assoc]
    rw [neg_div] at h1
    linarith
  rw [le_div_iff₀ ht0] at h5
  change Gen.excess m n (q • x) ≤ _
  linarith [mul_le_mul_of_nonneg_left ht.le h4, mul_nonneg hη.le (sq_nonneg L)]

end LJ.Exp.Rescale
