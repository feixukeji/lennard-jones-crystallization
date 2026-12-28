import LJExp.Comparison.Charges
import LJExp.SuperBox

/-! # The interaction lost on removal of marked failures

Only the free endpoints need to be separated. The estimate is uniform
in the number, locations and mutual distances of the removed particles.
The radius is chosen after the tolerance of the marked failures.
-/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low Labels

variable {m n ρ a ℓ R δ : ℝ}

lemma decay_separated (hn : 2 < n) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (T : Finset ι) (y : ι → Plane), Sep ρ y T →
      ∀ z : Plane, ∑ i ∈ T, dcy n (y i - z) ≤ C := by
  let f := fun p => dcy n (intPt p)
  let D := (1 + 2 * 2 / ρ) ^ 2
  have hf : Summable f := GB.summable_dcy_int hn
  have hf₀ (p) : 0 ≤ f p := (dcy_pos _ _).le
  have h₀ : 0 ≤ ∑' p, f p := tsum_nonneg hf₀
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨D * 3^n * (∑' p, f p) + 1, by positivity, ?_⟩
  intro ι T y hy z
  let g := fun i => idx (y i - z)
  let S := T.image g
  have h (i) : ‖y i - z - intPt (g i)‖ ≤ 2 := norm_cell (mem_cell_idx _)
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := g)
    (fun i hi => Finset.mem_image_of_mem g hi)]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.sum_le_tsum S (fun p _ => hf₀ p))
    (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let B := T.filter (fun i => g i = p)
  have hB : (B.card : ℝ) ≤ D := by
    refine card_le_disc hρ (by norm_num : (0 : ℝ) ≤ 2) B y (hy.mono (Finset.filter_subset _ _))
      (intPt p + z) fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2, add_comm, ← sub_sub]
    exact h i
  have h₁ (i) (hi : i ∈ B) : dcy n (y i-z) ≤ 3^n * f p := by
    refine kd_le_of (by linarith) (by norm_num) ?_
    rw [← (Finset.mem_filter.mp hi).2]
    have h₂ := norm_le_norm_add_norm_sub (y i-z) (intPt (g i))
    linarith [h i, norm_nonneg (y i-z)]
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hB (mul_nonneg (by positivity) (hf₀ _))

theorem far_absolute (hn : 2 < n) (hm : n < m) (hρ : 0 < ρ) (hd : 0 < δ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {ι : Type} (T : Finset ι) (y : ι → Plane), Sep ρ y T →
      ∀ z : Plane, (∀ i ∈ T, r ≤ ‖y i - z‖) →
        ∑ i ∈ T, |Gen.V m n ‖y i - z‖| ≤ δ := by
  let p := (2+n)/2
  have hp : 2 < p := by unfold p; linarith
  have hpn : p < n := by unfold p; linarith
  obtain ⟨A,hA,h⟩ := decay_separated hp hρ
  obtain ⟨B,hB,h'⟩ := SPair.abs_V_le hn hm one_pos
  have ht : Tendsto (fun r : ℝ => B * (1+r)^(-(n-p)) * A) atTop (𝓝 0) := by
    have hj : Tendsto (fun r : ℝ => 1+r) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun r => by simp) tendsto_id
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.mpr hpn)).comp hj).const_mul B).mul_const A
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds hd))).exists
  refine ⟨r,hr,?_⟩
  intro ι T y hy z hz
  have h₁ (i) (hi : i ∈ T) : |Gen.V m n ‖y i - z‖| ≤ B * (1+r)^(-(n-p)) * dcy p (y i-z) := by
    rw [mul_assoc]
    exact (h' _ (hr.trans (hz i hi))).trans (mul_le_mul_of_nonneg_left
      (dcy_far hpn.le (zero_le_one.trans hr) (hz i hi)) hB)
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h T y hy z) (by positivity)).trans hr'

variable {ι : Type} [Fintype ι] {K : ι → Prop} {τ b q e C B : ℝ}
    {w : Bits} {x y : ι → Plane}

def removedCost (m n ℓ b : ℝ) (K : ι → Prop) (x y : ι → Plane) :=
  ∑ j ∈ Finset.univ.filter (fun j => ¬ Hexagonal b (Gen.resc ℓ x) j),
    ∑ i ∈ Finset.univ.filter (fun i => ¬ K i),
      (Gen.V m n ‖x i - x j‖ - Gen.V m n ‖y i - y j‖)

omit [Fintype ι] in
lemma free_far (ha : 0 < a) (hl : a ≤ ℓ) (h : Parameters τ b q R e)
    (hk : K = border τ R (Gen.resc ℓ x))
    (he : Relative e (Gen.resc ℓ x) (Gen.resc ℓ y)) {i : ι} (hi : ¬ K i) :
    (∀ j, i ≠ j → a/2 ≤ ‖y i-y j‖) ∧
    (∀ j, ¬ Hexagonal b (Gen.resc ℓ x) j → R * a/2 ≤ ‖y i-y j‖) := by
  have hl' := ha.trans_le hl
  have hbase := aLJ_pos
  have hu : 1/2 ≤ 1-e := by linarith [h.upper]
  have h₁ (j) := he.lower j i
  have hc : 0 < aLJ/ℓ := div_pos aLJ_pos hl'
  obtain ⟨ν,hν⟩ := free_kept h hk hi
  constructor
  · intro j hj
    have hg := Labels.sep hν h.middle hj.symm
    rw [norm_sub_rev] at hg
    have hd := h₁ j
    rw [resc_norm hl' y] at hd
    apply le_of_mul_le_mul_left _ hc
    have h₂ : aLJ/ℓ * (a/2) ≤ aLJ/2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl']
      linarith [mul_le_mul_of_nonneg_left hl aLJ_pos.le]
    refine h₂.trans (le_trans ?_ hd)
    nlinarith only [aLJ_pos, mul_le_mul (by linarith [h.upper] : 9/10 ≤ 1-e) hg
      (by positivity) (by linarith)]
  · intro j hj
    have hbad : ¬ Hexagonal τ (Gen.resc ℓ x) j := by
      rintro ⟨μ,hm⟩
      exact hj ⟨μ,relax hm h.small⟩
    have hr : R * aLJ ≤ ‖Gen.resc ℓ x i - Gen.resc ℓ x j‖ :=
      le_of_not_ge fun hd => hi (hk.symm ▸ ⟨j,hbad,hd⟩)
    have hd := h₁ j
    rw [resc_norm hl' y] at hd
    have hR : 0 ≤ R := by linarith [h.radius]
    apply le_of_mul_le_mul_left _ hc
    refine le_trans ?_ ((mul_le_mul hu hr (by positivity) (by linarith)).trans hd)
    rw [div_mul_eq_mul_div, div_le_iff₀ hl']
    linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hR aLJ_pos.le)]

theorem removal (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hd : 0 < δ) :
    ∃ D : ℝ, 10 ≤ D ∧ ∀ {ℓ τ b q R e : ℝ}, a ≤ ℓ → D ≤ R → Parameters τ b q R e →
      ∀ {ι : Type} [Fintype ι] {K : ι → Prop} {x y : ι → Plane},
      K = border τ R (Gen.resc ℓ x) → Relative e (Gen.resc ℓ x) (Gen.resc ℓ y) →
        |removedCost m n ℓ b K x y| ≤ δ * failures b (Gen.resc ℓ x) := by
  obtain ⟨r,hr,h⟩ := far_absolute hn hm (half_pos ha) (half_pos hd)
  refine ⟨max 10 (2*r/a), le_max_left _ _, ?_⟩
  intro ℓ τ b q R e hl hR hp ι inst K x y hk he
  let T := Finset.univ.filter fun i => ¬K i
  let J := Finset.univ.filter fun j => ¬ Hexagonal b (Gen.resc ℓ x) j
  have ht : r ≤ R*a/2 := by
    linarith only [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hR)]
  have h₁ (v : ι → Plane) (hv : Relative e (Gen.resc ℓ x) (Gen.resc ℓ v))
      (j : ι) (hj : j ∈ J) : ∑ i ∈ T, |Gen.V m n ‖v i - v j‖| ≤ δ/2 := by
    have h₂ (i) (hi : i ∈ T) := free_far ha hl hp hk hv (Finset.mem_filter.mp hi).2
    exact h T v (fun i hi k _ => (h₂ i hi).1 k) (v j)
      fun i hi => ht.trans ((h₂ i hi).2 j (Finset.mem_filter.mp hj).2)
  have hx : Relative e (Gen.resc ℓ x) (Gen.resc ℓ x) := by
    intro i j
    rw [sub_self, sub_self, sub_zero, norm_zero]
    exact mul_nonneg hp.pos.le (norm_nonneg _)
  rw [failures, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm δ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => abs_sub _ _).trans ?_)
  rw [Finset.sum_add_distrib]
  exact (add_le_add (h₁ x hx j hj) (h₁ y he j hj)).trans_eq (add_halves δ)

end LJ.Exp.Comparison
