import LJExp.Finite.Exact.Balance

/-! # Exact area accounting for arbitrary bounded convex domains

The same stress is used on all intersections with the translated grid.
At `t = 1` the term charged by actual area is the entire pressure.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Low (Site cI)
open Pinned (ee ee_mono)

variable {m n β τ θ μ σ u s k ρ α κ tp J : ℝ} {Q Λ : Set Plane} {N : ℕ}
  {χ : ℝ → ℝ}

lemma free_clipped (d : Box) (hn : 2 < d.n) (hm : d.n < d.m)
    (hl : 0 < d.ℓ) (τ θ μ : ℝ) (Q : Set Plane) :
    cI Q (localWeight d.m d.n d.β d.ℓ τ θ μ ∅ 0) = clippedSum d τ θ μ Q := by
  unfold cI clippedSum
  refine tsum_congr fun N => ?_
  rw [rewarded,mul_left_comm,← lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
  change localWeight _ _ _ _ _ _ _ _ _ (Low.im x) = ee _ * ee _
  rw [localWeight,free_score hn hm hl hx,ee_add]

lemma translate_clip (hu : 0 < u) (hc : Convex ℝ Λ) (hΛ : MeasurableSet Λ) (s : ℝ) (j : Site) :
    ∃ Q : Set Plane, Convex ℝ Q ∧ MeasurableSet Q ∧ Q ⊆ Local.square 0 u ∧
      volume Q = volume (tile Λ u s j) ∧ ∀ m n β ℓ τ θ μ : ℝ,
      cI (tile Λ u s j) (localWeight m n β ℓ τ θ μ ∅ 0) =
      cI Q (localWeight m n β ℓ τ θ μ ∅ 0) := by
  let v : Plane := !₂[(s-j.1)*u,(s-j.2)*u]
  let Q := (· + -v) ⁻¹' tile Λ u s j
  have ht : Convex ℝ (tile Λ u s j) := by
    rw [show tile Λ u s j = Λ ∩ Local.square (origin u s j) u by
      ext x; exact and_congr_right fun _ => grid_iff hu _]
    exact hc.inter (convex_square _ _)
  refine ⟨Q,?_,(measurable_id.add_const _ ) (tile_measurable hΛ _ _ _),?_,
    measure_preimage_add_right volume (-v) _,?_⟩
  · intro x hx y hy a b ha hb hab
    have h := ht (show x + -v ∈ tile Λ u s j from hx) hy ha hb hab
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
    exact h
  · intro x hx
    have h : x + -v + v ∈ Local.square 0 u := tile_subset hu (show x + -v ∈ tile Λ u s j from hx)
    simpa only [neg_add_cancel_right] using h
  · intro m n β ℓ τ θ μ
    exact (Low.cI_translate _ _ fun I _ x => free_translate _ _ _ _ _ _ _ _ x).symm

def covers (Λ : Set Plane) (u : ℝ) (K : ℕ) :=
  ∀ s : ℝ, ∃ I : Finset Site, (∀ y ∈ Λ, grid u s y ∈ I) ∧ I.card ≤ K

theorem convex_product (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ Real.exp (α*β) →
    ∃ σ ∈ Icc 0 J, ∀ Λ : Set Plane, Convex ℝ Λ → MeasurableSet Λ → volume Λ ≠ ⊤ →
    ∀ K : ℕ, covers Λ u K →
      let μ := σ - Comparison.siteFree m n χ κ β 1 - 2/u
      cutProduct Λ u (localWeight m n β (Gen.spacing m n) p.τ α μ ∅ 0) ≤
        ee (σ*(rT m n 1*(volume Λ).toReal) + K*(u+1)) *
          (uniformRatio m n tp β u p χ κ (Real.exp (α*β)) J)^K := by
  obtain ⟨k₀,hk,h⟩ := closed_clipped_reward hn hm hχ htp
  refine ⟨k₀,hk,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hh⟩ := h κ hκ hκ' b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpk J hJ
  obtain ⟨a,ha,hh'⟩ := hh p hp hpr hpk J hJ
  refine ⟨a,ha,?_⟩
  intro α hα hα'
  filter_upwards [hh' α hα hα'] with β hβ u hu hu'
  obtain ⟨σ,hσ,h₁⟩ := hβ 1 ⟨le_rfl,htp⟩ u hu hu'
  refine ⟨σ,hσ,?_⟩
  intro Λ hc hΛ hv K hK μ
  let R := uniformRatio m n tp β u p χ κ (Real.exp (α*β)) J
  let W := localWeight m n β (Gen.spacing m n) p.τ α μ ∅ 0
  have hg : gT m n 1 = 0 := by rw [gT_eq hn hm one_pos,Real.one_rpow]; ring
  have ha' : ell m n 1 = Gen.spacing m n := by simp [ell]
  refine iSup_le fun s => iSup_le fun _ => ?_
  obtain ⟨I,hI,hI'⟩ := hK s
  refine iInf_le_of_le I (iInf_le_of_le hI ?_)
  let D := tile Λ u s
  let F := fun j => σ*(rT m n 1*(volume (D j)).toReal)+(u+1)
  have h₂ (j) : cI (D j) W ≤ ee (F j) * R := by
    obtain ⟨Q,hQ,hQm,hs,hv',he⟩ := translate_clip (zero_lt_one.trans_le hu) hc hΛ s j
    have h₃ := (le_max_right _ _).trans (h₁ Q hQ hQm hs)
    rw [← free_clipped (canonical m n β 1 u) hn hm (ell_pos hn hm one_pos),field,clippedPressure,hg,hv'] at h₃
    simp only [canonical,Box.ℓ,ha',mul_zero,zero_mul,zero_add,add_assoc] at h₃
    exact (he m n β (Gen.spacing m n) p.τ α μ).le.trans h₃
  have h₃ : (⋃ j ∈ I, D j) = Λ := by
    exact Subset.antisymm (iUnion₂_subset fun _ _ _ hx => hx.1)
      (fun y hy => mem_iUnion₂.mpr ⟨_,hI y hy,hy,rfl⟩)
  have hd : (I : Set Site).PairwiseDisjoint D := fun _ _ _ _ hij =>
    disjoint_left.mpr fun _ hx hy => hij (hx.2.symm.trans hy.2)
  have h₄ : ∑ j ∈ I, (volume (D j)).toReal = (volume Λ).toReal := by
    have hf (j) : volume (D j) ≠ ⊤ := ne_top_of_le_ne_top hv (measure_mono fun _ hx => hx.1)
    rw [← ENNReal.toReal_sum (fun j _ => hf j),
      ← measure_biUnion_finset hd (fun _ _ => tile_measurable hΛ _ _ _),h₃]
  have h₅ : ∑ j ∈ I, F j ≤ σ*(rT m n 1*(volume Λ).toReal) + K*(u+1) := by
    unfold F
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₄,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI') (by positivity))
  refine le_trans (Finset.prod_le_prod (fun j _ => h₂ j)) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,show ∏ j ∈ I, ee (F j) = ee (∑ j ∈ I, F j) by
    rw [ee,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]; rfl]
  exact mul_le_mul' (ee_mono h₅) (pow_le_pow_right₀ (show 1 ≤ R from le_max_left _ _) hI')

def wallCount (k u : ℝ) (N : ℕ) := ⌊(k+10)^2*N/u^2⌋₊

lemma wall_cover (hk : 0 < k) (hρ : 0 < ρ) (hN : 1 ≤ N) (hΛ : Local.HardBox ρ k N Λ)
    (hu : 1 ≤ u) (hw : u ≤ √N) : covers Λ u (wallCount k u N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu' := zero_lt_one.trans_le hu
  have hv : volume Λ ≠ 0 := by rw [hΛ.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨c,hc⟩ := Local.hard_widths hΛ.compact hΛ.convex hv (by positivity) hΛ.perimeter
  intro s
  obtain ⟨I,hI⟩ := (grid_finite hu' hΛ.compact.isBounded s).exists_finset_coe
  refine ⟨I,fun x hx => show grid u s x ∈ (I : Set Site) by rw [hI]; exact mem_image_of_mem _ hx,?_⟩
  let z : Plane := WithLp.toLp 2 (fun i => c i-4*u)
  have hsub : (⋃ j ∈ I, {x | grid u s x = j}) ⊆ Local.square z ((k+10)*√N) := by
    intro x hx i
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hy'⟩ := show j ∈ grid u s '' Λ by rw [← hI]; exact hj
    have hd := abs_le.mp ((Local.abs_coord_le (x-y) i).trans (grid_diam hu' hx hy'))
    rw [PiLp.sub_apply] at hd
    change c i - 4*u ≤ x i ∧ x i < c i - 4*u + (k+10)*√N
    constructor <;> linarith [(hc y hy i).1,(hc y hy i).2,show 0 < k*√N by positivity]
  have h₁ := measure_mono (μ := volume) hsub
  rw [tiles_area hu',Local.volume_square _ (by positivity),mul_pow,Real.sq_sqrt hn.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr h₁)

end LJ.Exp.Finite.Exact
