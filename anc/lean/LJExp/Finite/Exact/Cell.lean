import LJExp.Finite.Exact.Coordinates

/-! # Area of a period and a bound for the number of tiles -/

open MeasureTheory Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open LowStatement (TorusCell)

variable {Γ : AddSubgroup Site} {S : Finset Site} {g h : Site} {a u s : ℝ}

lemma fUn_fund (ha : 0 < a) (hS : Low.Reps Γ S) : TorusCell a Γ (Low.fUn a S) := by
  refine ⟨MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ =>
    (measurable_id.sub_const _) (Local.measurableSet_fdom _)),fun x => ?_⟩
  let q : Site := (⌊(x 0-x 1/√3)/a⌋,⌊x 1/(√3/2*a)⌋)
  obtain ⟨v,⟨hv,hvq⟩,hun⟩ := hS q
  refine ⟨v-q,⟨hvq,mem_iUnion₂.mpr ⟨v,hv,?_⟩⟩,?_⟩
  · change x + triPoint a (v-q) - triPoint a v ∈ Local.fdom a
    rw [Low.triPoint_sub',show x + (triPoint a v - triPoint a q) - triPoint a v =
      x - triPoint a q by abel]
    exact (Local.mem_fdom_iff ha x q).mpr rfl
  rintro p ⟨hp,hx⟩
  obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp hx
  have hq : t-p = q := (Local.mem_fdom_iff ha x _).mp (by
    rw [Low.triPoint_sub',show x - (triPoint a t - triPoint a p) =
      x + triPoint a p - triPoint a t by abel]; exact he)
  have ht' := hun t ⟨ht,by rw [← hq,sub_sub_cancel]; exact hp⟩
  rw [← hq,← ht',sub_sub_cancel]

lemma cell_volume (ha : 0 < a) (hd : Low.dt g h ≠ 0) (s : ℝ) :
    volume (cell a g h s) = ENNReal.ofReal ((periods g h).index*(√3/2*a^2)) := by
  have hi : (periods g h).index ≠ 0 := by rw [periods_index hd]; omega
  obtain ⟨S,hS⟩ := Low.exists_reps_any _ hi
  have hc := cell_fund ha hd s
  have hf := fUn_fund ha hS
  rw [Low.volume_fund hc.meas hf.meas hc.rep hf.rep,Low.volume_fUn ha,Low.card_reps hS]

def periodCount (a u : ℝ) (N : ℕ) := ⌊(40^2*(√3/2*a^2))*N/u^2⌋₊

theorem cell_cover (ha : 0 < a) (hd : Low.dt g h ≠ 0) (hu : 0 < u)
    (hs : s ∈ Ico (0:ℝ) 1)
    (hl : ∀ x y, ‖coords a g h x - coords a g h y‖ ≤ 4*‖x-y‖/u) :
    covers (cell a g h s) u (periodCount a u (periods g h).index) := by
  intro r
  let X := grid u r '' cell a g h s
  have hb (I : Finset Site) (hi : (I : Set Site) ⊆ X) :
      I.card ≤ periodCount a u (periods g h).index := by
    have hsub : (⋃ j ∈ I, {x | grid u r x = j}) ⊆ (40:ℝ) • cell a g h (1/2) := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨y,hy,hy'⟩ := hi hj
      have hxy := (hl x y).trans (show 4*‖x-y‖/u ≤ 16 by
        rw [div_le_iff₀ hu]; linarith [grid_diam hu hx hy'])
      refine ⟨(40:ℝ)⁻¹ • x,?_,smul_inv_smul₀ (by norm_num : (40:ℝ) ≠ 0) _⟩
      rw [cell_eq] at hy ⊢
      intro i
      have h₁ := abs_le.mp ((Local.abs_coord_le _ i).trans hxy)
      rw [PiLp.sub_apply] at h₁
      have h₂ := hy i
      have he (v : ℝ) : origin 1 v 0 i = -v := by fin_cases i <;> simp [origin]
      rw [he] at h₂
      have hc : coords a g h ((40:ℝ)⁻¹ • x) = (40:ℝ)⁻¹ • coords a g h x := by
        simpa using coords_affine a g h x x (40:ℝ)⁻¹ 0
      rw [he,hc,PiLp.smul_apply,smul_eq_mul]
      constructor <;> linarith [hs.1,hs.2]
    have h₁ := measure_mono (μ := volume) hsub
    rw [tiles_area hu,Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 40),
      finrank_euclideanSpace_fin,cell_volume ha hd,← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (h₁.trans_eq (by ring)))
  have hf : X.Finite := by
    by_contra hi
    obtain ⟨I,hI,hI'⟩ := Set.Infinite.exists_subset_card_eq hi (periodCount a u (periods g h).index+1)
    exact (Nat.not_succ_le_self _) (hI' ▸ hb I hI)
  exact ⟨hf.toFinset,fun y hy => hf.mem_toFinset.mpr (mem_image_of_mem _ hy),
    hb _ (fun _ hj => hf.mem_toFinset.mp hj)⟩

end LJ.Exp.Finite.Exact
