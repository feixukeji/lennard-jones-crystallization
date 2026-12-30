import LJExp.Finite.Exact.Means

/-! # Frozen pieces of the grid

Interior squares fit into a union of fundamental parallelograms of known
area. All other squares fit into discs about boundary sites. Neither the
set of sites nor its measurable clipping needs to be connected.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal Real
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)

variable {u ℓ a s : ℝ} {Λ : Set Plane} {S J : Finset Site} {j : Site}

def origin (u s : ℝ) (j : Site) : Plane := !₂[(j.1-s)*u,(j.2-s)*u]

lemma grid_iff (hu : 0 < u) (x : Plane) :
    grid u s x = j ↔ x ∈ Local.square (origin u s j) u := by
  have h (z : ℝ) (v : ℤ) : ⌊z/u+s⌋ = v ↔ (v-s)*u ≤ z ∧ z < (v-s)*u+u := by
    rw [Int.floor_eq_iff,← le_div_iff₀ hu,show (v-s)*u+u = (v+1-s)*u by ring,
      ← div_lt_iff₀ hu]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [grid,Prod.ext_iff,h]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2, fun h => ⟨h 0,h 1⟩⟩

lemma grid_diam (hu : 0 < u) {x y : Plane} (hx : grid u s x = j) (hy : grid u s y = j) :
    ‖x-y‖ ≤ 4*u := by
  have h₁ := mem_closedBall_iff_norm.mp (Local.square_subset_ball _ _ ((grid_iff hu _).mp hx))
  have h₂ := mem_closedBall_iff_norm.mp (Local.square_subset_ball _ _ ((grid_iff hu _).mp hy))
  rw [norm_sub_rev] at h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub x (origin u s j) y]

lemma grid_finite (hu : 0 < u) (hΛ : Bornology.IsBounded Λ) (s : ℝ) :
    (grid u s '' Λ).Finite := by
  obtain ⟨M,hM⟩ := hΛ.exists_norm_le
  let I := Icc ⌊-M/u+s⌋ ⌊M/u+s⌋
  have hI : I.Finite := finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  have h (i) : ⌊x i/u+s⌋ ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((Local.abs_coord_le x i).trans (hM x hx))
    exact ⟨Int.floor_mono (by gcongr),Int.floor_mono (by gcongr)⟩
  exact ⟨h 0,h 1⟩

lemma tiles_area (hu : 0 < u) (s : ℝ) (J : Finset Site) :
    volume (⋃ j ∈ J, {x | grid u s x = j}) = ENNReal.ofReal (J.card*u^2) := by
  have he (j : Site) : {x | grid u s x = j} = Local.square (origin u s j) u :=
    Set.ext fun x => grid_iff hu x
  have hd : (J : Set Site).PairwiseDisjoint fun j => {x | grid u s x = j} :=
    fun _ _ _ _ hij => disjoint_left.mpr fun _ hx hy => hij (Eq.trans (Eq.symm hx) hy)
  rw [measure_biUnion_finset hd (fun j _ => by rw [he]; exact Local.measurableSet_square _ _)]
  simp_rw [he,Local.volume_square _ hu.le]
  rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

def clear (ℓ u s : ℝ) (S : Finset Site) (j : Site) : Prop :=
  ∀ x, grid u s x = j → ∀ q ∉ S, 4*ℓ*u < ‖x-triPoint ℓ q‖

lemma clear_area (hl : 0 < ℓ) (hu : 1 ≤ u) (hJ : ∀ j ∈ J, clear ℓ u s S j) :
    J.card*u^2 ≤ S.card * (√3/2*ℓ^2) := by
  have h : (⋃ j ∈ J, {x | grid u s x = j}) ⊆ Low.fUn ℓ S := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    let q : Site := (⌊(x 0-x 1/√3)/ℓ⌋,⌊x 1/(√3/2*ℓ)⌋)
    have hq := (Local.mem_fdom_iff hl x q).mpr rfl
    refine mem_iUnion₂.mpr ⟨q,?_,hq⟩
    by_contra hn
    nlinarith [hJ j hj x hx q hn,Low.fdom_norm hl hq]
  have h₁ := measure_mono (μ := volume) h
  rwa [tiles_area (zero_lt_one.trans_le hu),Low.volume_fUn hl,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁

private lemma near_boundary (hl : 0 < ℓ) (hle : ℓ ≤ a) (hu : 1 ≤ u)
    (hΛ : Local.FrozenBox ℓ S Λ) (hj : j ∈ grid u s '' Λ) (hc : ¬ clear ℓ u s S j)
    (z : Plane) (hz : grid u s z = j) :
    ∃ p ∈ Low.bdr 1 1 S, ‖z - triPoint ℓ p‖ ≤ (20+21*a)*u := by
  obtain ⟨x,hx,hx'⟩ := hj
  obtain ⟨p,hp,hp'⟩ := hΛ.2 x hx
  unfold clear at hc
  push Not at hc
  obtain ⟨y,hy,q,hq,hd⟩ := hc
  obtain ⟨v,hv,hv'⟩ := near_edge hp hq
  refine ⟨v,hv,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hv' hl.le
  rw [← Low.triPoint_sub',← Low.triPoint_sub',mul_left_comm ℓ 4,← Gen.triPoint_one_norm _ hl,
    ← Gen.triPoint_one_norm _ hl,Low.triPoint_sub',Low.triPoint_sub',norm_sub_rev] at h₁
  have h₂ := Low.voronoi_dist hl hp'
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (triPoint ℓ p) x (triPoint ℓ q)
  rw [norm_sub_rev (triPoint ℓ p) x] at h₃
  have hu' := zero_lt_one.trans_le hu
  linarith only [h₁,h₂,h₃,hd,grid_diam hu' hx' hy,grid_diam hu' hz hx',
    norm_sub_le_norm_sub_add_norm_sub x y (triPoint ℓ q),
    norm_sub_le_norm_sub_add_norm_sub z x (triPoint ℓ p),
    norm_sub_le_norm_sub_add_norm_sub z (triPoint ℓ p) (triPoint ℓ v),
    le_mul_of_one_le_right hl.le hu,mul_le_mul_of_nonneg_right hle hu'.le]

lemma rim_area (hl : 0 < ℓ) (hle : ℓ ≤ a) (hu : 1 ≤ u)
    (hΛ : Local.FrozenBox ℓ S Λ) (hJ : ∀ j ∈ J, j ∈ grid u s '' Λ ∧ ¬ clear ℓ u s S j) :
    J.card*u^2 ≤ π*(20+21*a)^2*u^2*bdry S := by
  let r := (20+21*a)*u
  have ha := hl.trans_le hle
  have hr : 0 ≤ r := by unfold r; positivity
  have h : (⋃ j ∈ J, {x | grid u s x = j}) ⊆
      ⋃ p ∈ Low.bdr 1 1 S, Metric.closedBall (triPoint ℓ p) r := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,h⟩ := near_boundary hl hle hu hΛ (hJ j hj).1 (hJ j hj).2 z hz
    exact mem_iUnion₂.mpr ⟨p,hp,mem_closedBall_iff_norm.mpr h⟩
  have h₁ := (measure_mono (μ := volume) h).trans (measure_biUnion_finset_le _ _)
  rw [tiles_area (zero_lt_one.trans_le hu)] at h₁
  simp_rw [Measure.addHaar_closedBall_center volume _ r,Local.volume_disc hr] at h₁
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  refine h₁.trans_eq ?_
  rw [bdry_eq]; unfold r; ring

end LJ.Exp.Finite.Exact
