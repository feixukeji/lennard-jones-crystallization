import LJExp.Finite.Exact.Branch

/-! # The pressure term for every admissible hard-wall density -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Low (Site cI)
open Pinned (ee ee_mono)
open LowStatement (partition)

variable {m n β τ θ₀ σ k ρ α η κ u L J : ℝ} {Λ : Set Plane} {N : ℕ}
  {χ : ℝ → ℝ}

theorem wall_product (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hk : 0 < k) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 12 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → p.q ≤ 1/10000 → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ η₀ α₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < α₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∀ u : ℝ, 1 ≤ u → u ≤ Real.exp (α*β) →
    ∃ t ∈ Icc (1-η) 1, ρ ≤ rT m n t ∧ ∃ μ : ℝ, ∀ N : ℕ, 1 ≤ N → u ≤ √N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
      cutProduct Λ u (localWeight m n β (ell m n t) p.τ α μ ∅ 0) ≤
        ee ((μ+Comparison.siteFree m n χ κ β t+2/u)*N + wallCount k u N*(u+1)) *
          (branchRatio m n η β u p χ κ (Real.exp (α*β)) J)^wallCount k u N := by
  obtain ⟨k₀,hk₀,h⟩ := expanded_reward hn hm hχ
  refine ⟨k₀,hk₀,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hs⟩ := h κ hκ hκ' b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hq hpr hpk J hJ
  obtain ⟨e,a,he,he',ha,hh⟩ := hs p hp hq hpr hpk J hJ
  refine ⟨e,a,he,he',ha,?_⟩
  intro η hη hη' α hα hα'
  have hη₁ := hη'.trans he'
  filter_upwards [hh α hα hα',choose_branch hn hm hη hη₁ hJ] with β hβ hroot ρ hρ hd u hu hu'
  let B := Real.exp (α*β)
  let R := branchRatio m n η β u p χ κ B J
  obtain ⟨t,ht,σ,hσ,htρ,hg,h₁,h₂⟩ := hroot ρ hρ hd u p χ κ B
  let μ := field m n χ κ β t u σ
  let W := localWeight m n β (ell m n t) p.τ α μ ∅ 0
  have ht' : t ∈ Icc (1-e) 1 := ⟨(sub_le_sub_left hη' _).trans ht.1,ht.2⟩
  have hl := ell_pos hn hm (show 0 < t by linarith [ht.1])
  have h₃ := hβ t ht' u hu hu' σ hσ hg
  refine ⟨t,ht,htρ,μ,?_⟩
  intro N hN hw Λ hΛ
  refine iSup_le fun s => iSup_le fun _ => ?_
  obtain ⟨I,hI,hI'⟩ := wall_cover hk hρ hN hΛ hu hw s
  refine iInf_le_of_le I (iInf_le_of_le hI ?_)
  let D := tile Λ u s
  let G := β*gT m n t+σ
  let F := fun j => G*(rT m n t*(volume (D j)).toReal)+(u+1)
  have hmΛ := hΛ.compact.isClosed.measurableSet
  have h₄ (j) : cI (D j) W ≤ ee (F j) * R := by
    obtain ⟨Q,hQ,hQm,hsub,hv,he⟩ := translate_clip (one_pos.trans_le hu) hΛ.convex hmΛ s j
    have hz := h₃ Q hQ hQm hsub
    dsimp only at hz
    rw [← free_clipped (canonical m n β t u) hn hm hl,expandedPressure,hv] at hz
    refine (he m n β (ell m n t) p.τ α μ).le.trans (hz.trans ?_)
    exact (mul_le_mul_right h₂ _).trans_eq (by rw [← mul_assoc,← ee_add,add_assoc])
  have h₅ : (⋃ j ∈ I, D j) = Λ := by
    exact Subset.antisymm (iUnion₂_subset fun _ _ _ hx => hx.1)
      (fun y hy => mem_iUnion₂.mpr ⟨_,hI y hy,hy,rfl⟩)
  have hdis : (I : Set Site).PairwiseDisjoint D := fun _ _ _ _ hij =>
    disjoint_left.mpr fun _ hx hy => hij (hx.2.symm.trans hy.2)
  have h₆ : ∑ j ∈ I, (volume (D j)).toReal = N/ρ := by
    have hf (j) : volume (D j) ≠ ⊤ :=
      ne_top_of_le_ne_top hΛ.compact.measure_lt_top.ne (measure_mono fun _ hx => hx.1)
    rw [← ENNReal.toReal_sum (fun j _ => hf j),
      ← measure_biUnion_finset hdis (fun _ _ => tile_measurable hmΛ _ _ _),h₅,hΛ.area,
      ENNReal.toReal_ofReal (by positivity)]
  have h₇ : ∑ j ∈ I, F j ≤ (μ+Comparison.siteFree m n χ κ β t+2/u)*N + wallCount k u N*(u+1) := by
    unfold F
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₆,Finset.sum_const,nsmul_eq_mul]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI') (by positivity))
    rw [show G*(rT m n t*(N/ρ)) = G*(rT m n t/ρ)*N by ring]
    unfold G μ field
    rw [h₁]; ring
  refine le_trans (Finset.prod_le_prod (fun j _ => h₄ j)) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,show ∏ j ∈ I, ee (F j) = ee (∑ j ∈ I, F j) by
    rw [ee,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]; rfl]
  exact mul_le_mul' (ee_mono h₇) (pow_le_pow_right₀ (show 1 ≤ R from le_max_left _ _) hI')

private lemma wall_cut_wide (hn : 2 < n) (hm : n < m) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ {ρ k : ℝ}, 0 < ρ → ∀ {N : ℕ}, 1 ≤ N → ∀ {Λ : Set Plane}, Local.HardBox ρ k N Λ →
    ∀ {β θ u ℓ : ℝ}, 1 ≤ β → 0 ≤ θ → 1 ≤ u → 0 < ℓ → ∀ τ μ L E : ℝ, 0 < L →
      let U := Gen.energy m n (N := N)
      let H := failures ℓ τ (N := N)
      ee (μ*N - β*(A*(L+D)+16*θ*ℓ)*N*bn n u) *
          rewardOn β θ Λ U H (band β (N*Gen.e m n) L E U H) ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ ∅ 0) := by
  obtain ⟨A,D,hA,hD,h⟩ := cut_reward hn hm
  refine ⟨A,D+|Gen.e m n|,hA,by positivity,?_⟩
  intro ρ k hρ N hN Λ hΛ β θ u ℓ hb ht hu hl τ μ L E hL U H
  have he := Low.hard_ens hn hm hρ hN hΛ 0
  have hH : Measurable H :=
    measurable_hexCount _ (fun x => Gen.resc ℓ x) (fun i => by unfold Gen.resc; fun_prop) id
  rw [show L+(D+|Gen.e m n|) = L+|Gen.e m n|+D by ring]
  refine h he.meas he.fin he.mU hH (one_pos.trans_le hb) ht hl hu τ μ ∅ 0
    ⟨0,fun _ => by simp⟩ ?_ _ _ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact (free_score hn hm hl hx).symm.le
  · intro x hx
    have h₁ := hx.1.trans (div_le_self (by positivity) hb)
    change U x ≤ _
    linarith only [h₁,mul_le_mul_of_nonneg_left (le_abs_self (Gen.e m n)) (Nat.cast_nonneg (α := ℝ) N)]

/-- The same geometric error at every density. There is no excess-volume
term, even for a strict inequality in the density constraint. -/
theorem expanded_core_ratio (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hk : 0 < k)
    (hτ : 0 < τ) (hθ : 0 < θ₀) (hL : 0 < L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 12 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → p.q ≤ 1/10000 → r ≤ p.r → p.τ ≤ τ/2 → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ η₀ α₀ C : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < α₀ ∧ α₀ ≤ θ₀ ∧ 0 < C ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
      let E := bn n u
      let U := Gen.energy m n (N := N)
      let H := wallHex m n τ (N := N)
      rewardOn β α Λ U H (band β (N*Gen.e m n) L E U H) ≤
        ee (Real.log (partition β Λ U) + C*β*N*E) *
          (branchRatio m n η β u p χ κ (Real.exp (α*β)) J)^wallCount k u N := by
  have ha := ell_pos hn hm (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨k₁,e₁,hk₁,he₁,_,h₁⟩ := hard_trial_lower hn hm hχ (by norm_num : (1:ℝ) < 2) hk
  obtain ⟨k₂,hk₂,h₂⟩ := wall_product hn hm hχ hk
  obtain ⟨e₃,he₃,_,htest⟩ := expanded_test hn hm hτ
  obtain ⟨A,D,hA,hD,h₃⟩ := wall_cut_wide hn hm
  refine ⟨min k₁ k₂,lt_min hk₁ hk₂,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨a₁,B,b₁,ha₁,hB,hb₁,hlow⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨r,hr,hs⟩ := h₂ κ hκ (hκ'.trans (min_le_right _ _)) b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hq hpr hpt hpk J hJ
  obtain ⟨e₂,a₂,he₂,he₂',ha₂,hup⟩ := hs p hp hq hpr hpk J hJ
  let C := B+A*(L+D)+16*ell m n (1/2)+(2*(k+10)^2+2)
  refine ⟨min e₂ (min e₁ e₃),min θ₀ (min 1 (min a₁ a₂)),C,by positivity,
    (min_le_left _ _).trans he₂',by positivity,min_le_left _ _,by unfold C; positivity,?_⟩
  intro η hη hη' α hα hα'
  simp only [le_min_iff] at hα' hη'
  filter_upwards [hup η hη hη'.1 α hα hα'.2.2.2,eventually_ge_atTop b₁] with
    β h₄ hβ ρ hρ hρ' N hN Λ hΛ u hu hu' hw E U H
  have hb₀ := hb₁.trans hβ
  have hb' := one_pos.trans_le hb₀
  have hc := power_cap hα hα'.2.2.1 hb₀ false
  obtain ⟨t,ht,hd,μ,h₅⟩ := h₄ ρ hρ hρ' u hu (hu'.trans hc.2)
  have ht₀ : 1/2 ≤ t := by linarith [ht.1,hη'.1]
  have hl := ell_pos hn hm (show 0 < t by linarith)
  have hZ := Real.log_le_log (Real.exp_pos _)
    (hlow β hβ t ⟨(sub_le_sub_left hη'.2.1 _).trans ht.1,by linarith [ht.2]⟩
      ρ hρ hρ' hd N hN Λ hΛ u hu (hu'.trans hc.1) hw)
  rw [Real.log_exp] at hZ
  have hi := h₃ hρ hN hΛ hb₀ hα.le hu hl p.τ μ L E hL
  have hj := h₅ N hN hw Λ hΛ
  have hH := htest t ⟨(sub_le_sub_left hη'.2.2 _).trans ht.1,ht.2⟩ p.τ hpt (N := N)
  refine (reward_band_mono hb' hα hH _ _ _ _).trans ?_
  let q := μ*N-β*(A*(L+D)+16*α*ell m n t)*N*bn n u
  apply (ENNReal.mul_le_mul_iff_right (show ee q ≠ 0 from
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ee_add]
  refine (hi.trans hj).trans (mul_le_mul_left (ee_mono ?_) _)
  have h₆ := (mul_le_of_le_one_left hl.le hα'.2.1).trans (Vibration.ell_lower hn hm
    (by norm_num : (0:ℝ)<1/2) ht₀)
  have h₇ := mul_le_mul_of_nonneg_right h₆
    (show 0 ≤ 16*β*N*bn n u by have := bn_pos n hu; positivity)
  unfold q E U C wallCount
  linarith only [hZ,h₇,count_budget (sq_nonneg (k+10)) hb₀ hu n N]

end LJ.Exp.Finite.Exact
