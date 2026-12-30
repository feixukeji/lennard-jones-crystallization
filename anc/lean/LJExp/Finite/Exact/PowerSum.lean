import LJExp.Finite.Exact.Power

/-! # Summation of the inverse-power estimate over the retained stars -/

open Finset Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace LJ.Exp.Finite.Exact
open Atlas Deformation Deformation.Gap
open Labels (Flag Stars)

variable {p q : ℝ} {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop}

lemma power_row (s : Stars K q y) (hp : 4 < p)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hb : Buffered K y)
    (z : Flag I) (M : ℕ) (hM : ∀ i j, 20*length y i j ≤ M) :
    ∑ j, directed p y z.1 j ≤
      (∑ v ∈ Vibration.cut M, selected s K p z v) +
        ∑ j ∈ univ.erase z.1, missing (p-2) 200 (pinsOf K) y z.1 j := by
  have hp' : ∀ i, ¬K i → ¬K i := fun _ => id
  have hsub : used s K M z ⊆ univ.erase z.1 := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨target_ne s hs hq hp' hb (mem_filter.mp hv).2,mem_univ _⟩
  have he : ∑ v ∈ Vibration.cut M, selected s K p z v = ∑ j ∈ used s K M z, directed p y z.1 j := by
    have hj : Set.InjOn (target s z) (↑((Vibration.cut M).filter (valid K y z.1)) : Set NZ) := by
      intro v hv w hw
      exact target_inj s hs hq hp' hb z (mem_filter.mp hv).2 (mem_filter.mp hw).2
    rw [used,sum_image hj,sum_filter]
    rfl
  have hz : directed p y z.1 z.1 = 0 := by
    rw [directed,length,sub_self,norm_zero,zero_div,Real.zero_rpow (by linarith : -p ≠ 0)]
  rw [he,← sum_erase_add _ _ (mem_univ z.1),hz,add_zero]
  have h₁ := sum_sdiff hsub (f := directed p y z.1)
  rw [← h₁,add_comm]
  refine add_le_add le_rfl ?_
  refine le_trans (b := ∑ j ∈ univ.erase z.1 \ used s K M z,
    missing (p-2) 200 (pinsOf K) y z.1 j) ?_
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => missing_nn _ _ _ _ _ _))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
  have hne := (mem_erase.mp hj').1
  have ho := unused s hs hq hp' hne (hM _ _) hj''
  have hl : 0 < length y z.1 j := lt_of_lt_of_le (by norm_num) (length_ge hs hne)
  rw [missing,ite_eq_left ho,directed,Deformation.weight,← Real.rpow_two,
    ← Real.rpow_sub hl,show -(p-2)-2 = -p by ring]

theorem power_sum (hp : 4 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] {K : I → Prop} {q : ℝ} {y : I → Plane},
    ∀ s : Stars K q y, (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → q ≤ 1/10000 → Buffered K y →
      sumPower p y / Gen.Z p ≤ Fintype.card I - p/6*dilation s + C*budget K q y := by
  have hp₀ : 0 < p := by linarith
  have hp' : 2 < p-2 := by linarith
  have hp₂ : 2 < p := by linarith
  have hz := Gen.Zn_pos hp₂
  obtain ⟨D,hD,h⟩ := power_linear hp₀
  obtain ⟨A,hA,hm⟩ := missing_sum hp' (by norm_num : (1:ℝ) ≤ 200)
  have hz' := Gen.Zn_pos hp'
  let C := (Gen.Z (p-2)*(8*p+16*D)+6*A)/(6*Gen.Z p)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro I inst K q y s hs hq hb
  have hi (i) : ¬K i → ¬K i := id
  let T := 6*(Fintype.card I:ℝ)-p*dilation s
  let E := (8*p+16*D)*budget K q y
  have h₁ : ∀ᶠ M : ℕ in atTop, ∀ i j, 20*length y i j ≤ M :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop _)
  have h₂ (r : ℝ) (hr : 2 < r) :
      Tendsto (fun M => ∑ v ∈ Vibration.cut M, Vibration.rad v^(-r)) atTop (𝓝 (Gen.Z r)) :=
    (Gen.summable_Z hr).hasSum.comp Vibration.tendsto_cut
  have h₃ : 6*sumPower p y ≤ Gen.Z p*T + Gen.Z (p-2)*E + 6*(A*Labels.kCount K) := by
    refine ge_of_tendsto ((((h₂ p hp₂).mul_const T).add ((h₂ _ hp').mul_const E)).add_const _) ?_
    filter_upwards [h₁] with M hM
    have h₄ := sum_le_sum (s := univ) fun z _ => power_row s hp hs hq hb z M hM
    rw [sum_add_distrib,sum_comm (s := univ) (t := Vibration.cut M)] at h₄
    have h₅ (f : I → ℝ) : (∑ z : Flag I, f z.1) = 6*∑ i, f i := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum]
    rw [h₅ (fun i => ∑ j, directed p y i j),
      h₅ (fun i => ∑ j ∈ univ.erase i, missing (p-2) 200 (pinsOf K) y i j)] at h₄
    refine h₄.trans (add_le_add ?_ ?_)
    · rw [sum_mul,sum_mul,← sum_add_distrib]
      exact sum_le_sum fun v _ => offset_power s hi hp₀ hs hq hb hD h v
    · have he : (pinsOf K).card = Labels.kCount K := by rw [Labels.kCount,Fintype.card_subtype]; rfl
      rw [← he]
      exact mul_le_mul_of_nonneg_left (hm _ y hs) (by norm_num)
  have h₄ : (Labels.kCount K:ℝ) ≤ budget K q y := by
    unfold budget; linarith [Labels.strain_nonneg q y,Nat.cast_nonneg (α := ℝ) (Labels.kCount K)]
  rw [div_le_iff₀ hz]
  have he : C*(6*Gen.Z p) = Gen.Z (p-2)*(8*p+16*D)+6*A := div_mul_cancel₀ _ (by positivity)
  have he' := congrArg (· * budget K q y) he
  unfold T E at h₃
  linarith only [h₃,he',mul_le_mul_of_nonneg_left h₄ hA.le]

end LJ.Exp.Finite.Exact
