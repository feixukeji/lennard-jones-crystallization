import LJExp.Finite.Exact.Wrapped

/-! # Passing a periodic reward to the product of clipped grand integrals -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open LowStatement (confs)
open Pinned (ee ee_mono)

variable {m n u β θ : ℝ} {N : ℕ} {g h b₁ b₂ : Site}

lemma wrapped_measurable (hn : 2 < n) (hm : n < m) (β τ θ μ u : ℝ) (g h : Site) :
    Measurable (Function.uncurry (wrappedWeight m n β τ θ μ u g h (N := N))) := by
  let a := Gen.spacing m n
  let Y := fun p : (Fin N → Plane) × ℝ => wrap a g h p.2 ∘ p.1
  have hy : Measurable Y := by
    refine Measurable.of_eval fun i => ?_
    have hc : Measurable fun p : (Fin N → Plane) × ℝ => coords a g h (p.1 i) :=
      (coords_cont a g h).measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    have hw : Measurable fun p : (Fin N → Plane) × ℝ => winding a g h p.2 (p.1 i) := by
      unfold winding grid
      exact ((((Local.measurable_coord 0).comp hc).div_const 1).add measurable_snd).floor.prodMk
        ((((Local.measurable_coord 1).comp hc).div_const 1).add measurable_snd).floor
    exact ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_of_countable (fun z => triPoint a (Local.perShift g h z))).comp hw)
  have hE : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm)]; exact Low.measurable_HF _ _
  have hH : Measurable (failures a τ (N := N)) :=
    measurable_hexCount _ (fun x => Gen.resc a x) (fun _ => by unfold Gen.resc; fun_prop) id
  exact ((((hE.comp hy).const_mul (-β)).add ((hH.comp hy).const_mul (θ*β))).const_add
    (μ*N) |>.sub ((((gridLoss_measurable m n u).comp hy).add_const (θ*N*(16*a/u))).const_mul β)
    ).exp.ennreal_ofReal

lemma wrapped_upper (hn : 2 < n) (hm : n < m) (hd : Low.dt g h ≠ 0)
    (he : periods g h = periods b₁ b₂) (hd' : Low.dt b₁ b₂ ≠ 0)
    (hu : 1 ≤ u) (hb : 0 < β) (ht : 0 ≤ θ) (N : ℕ) (τ μ s : ℝ) :
    let a := Gen.spacing m n
    (N.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x in confs (perDom m n b₁ b₂) N,
      wrappedWeight m n β τ θ μ u g h x s) ≤
        cutProduct (cell a g h s) u (localWeight m n β a τ θ μ ∅ 0) := by
  intro a
  have ha : 0 < a := Gen.spacing_pos hn hm
  have hc := cell_fund ha hd s
  have hc' := per_cell ha hd'
  rw [← he] at hc'
  let D := cell a g h s
  let W := fun x : Fin N → Plane => wrappedWeight m n β τ θ μ u g h x s
  have hW (γ : Fin N → periods g h) (x : Fin N → Plane) :
      W (fun i => x i + triPoint a (γ i).1) = W x := by
    have h₁ : wrap a g h s ∘ (fun i => x i + triPoint a (γ i).1) = wrap a g h s ∘ x :=
      funext fun i => wrap_add ha hd s _ _ (γ i).2
    unfold W wrappedWeight
    dsimp only
    unfold a at h₁
    rw [h₁]
  have h₁ : (∫⁻ x in confs (perDom m n b₁ b₂) N, W x) =
      ∫⁻ x in confs D N, W x := Low.lint_fund hc'.meas hc.meas hc'.rep hc.rep hW
  have hE : Measurable (Gen.energy m n (N := N)) := by
    rw [← funext (Low.HF_energy hn hm)]; exact Low.measurable_HF _ _
  have hH : Measurable (failures a τ (N := N)) :=
    measurable_hexCount _ (fun x => Gen.resc a x) (fun _ => by unfold Gen.resc; fun_prop) id
  have hv : volume D ≠ ⊤ := by rw [cell_volume ha hd]; exact ENNReal.ofReal_ne_top
  change (N.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x in confs (perDom m n b₁ b₂) N, W x) ≤ _
  rw [h₁]
  refine le_trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
    (averaged_cut hn hm hc.meas hv hE hH hb ht ha hu τ μ ∅ 0 ⟨0,fun _ => by simp⟩ ?_)
  · filter_upwards [ae_restrict_mem (show MeasurableSet (confs D N) from Low.measurableSet_pi hc.meas)]
      with x hx
    have hy : wrap a g h s ∘ x = x := by
      funext i
      rw [Function.comp_apply,wrap,show winding a g h s (x i) = 0 from hx i,
        Local.perShift_zero,Low.triPoint_zero',sub_zero]
    unfold W wrappedWeight
    dsimp only
    unfold a at hy
    rw [hy]
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact (free_score hn hm ha hx).symm.le

theorem periodic_band_cut (hn : 2 < n) (hm : n < m) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {b₁ b₂ g h : Site}, Low.dt g h ≠ 0 →
    periods g h = periods b₁ b₂ → Low.dt b₁ b₂ ≠ 0 →
    ∀ {u β θ : ℝ}, 1 ≤ u → 1 ≤ β → 0 ≤ θ →
    (∀ x y, ‖coords (Gen.spacing m n) g h x - coords (Gen.spacing m n) g h y‖ ≤
      4*‖x-y‖/u) → ∀ τ μ L E : ℝ, 0 < L →
      let a := Gen.spacing m n
      let U := perE m n b₁ b₂ (N := N)
      let H := torusHex m n τ b₁ b₂ (N := N)
      ee (μ*N - β*(C*(L+D)+80*θ*a)*N*bn n u) *
          rewardOn β θ (perDom m n b₁ b₂) U H (band β (N*Gen.e m n) L E U H) ≤
        ⨆ s ∈ Ico (0:ℝ) 1, cutProduct (cell a g h s) u (localWeight m n β a τ θ μ ∅ 0) := by
  obtain ⟨A,D,hA,hD,h₀⟩ := periodic_images hn hm
  refine ⟨3*A,D+|Gen.e m n|,by positivity,by positivity,?_⟩
  intro N hN b₁ b₂ g h hd he hd' u β θ hu hb ht hl τ μ L E hL a U H
  let Λ := perDom m n b₁ b₂
  let F := wrappedWeight m n β τ θ μ u g h (N := N)
  let R := ⨆ s ∈ Ico (0:ℝ) 1, cutProduct (cell a g h s) u (localWeight m n β a τ θ μ ∅ 0)
  have ha : 0 < a := Gen.spacing_pos hn hm
  have hb₀ := zero_lt_one.trans_le hb
  have h₁ : (N.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x in confs Λ N, ∫⁻ s in Ico (0:ℝ) 1, F x s) ≤ R := by
    have hmF : Measurable (Function.uncurry F) := wrapped_measurable hn hm _ _ _ _ _ _ _
    rw [lintegral_lintegral_swap hmF.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.factorial_ne_zero))]
    refine (setLIntegral_mono' measurableSet_Ico (g := fun _ => R) (fun s hs =>
      (wrapped_upper hn hm hd he hd' hu hb₀ ht N τ μ s).trans
        (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))).trans_eq ?_
    rw [setLIntegral_const,Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one]
  rw [rewardOn,mul_left_comm,← lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine le_trans (mul_le_mul_right (lintegral_mono_ae ?_) _) h₁
  have hΛ : MeasurableSet (confs Λ N) := Low.measurableSet_pi (per_cell ha hd').meas
  filter_upwards [ae_restrict_of_ae Low.ae_injective,ae_restrict_mem hΛ] with x hx hxΛ
  by_cases hs : x ∈ band β (N*Gen.e m n) L E U H
  · rw [indicator_of_mem hs]
    change ee _ * ee _ ≤ _
    rw [← ee_add]
    obtain ⟨B,hi,hy,henergy⟩ := as_periodic hn hm hN hd' hx hxΛ
    let T : PeriodicConfig := ⟨B,N,hN,x,hi⟩
    have hix : Function.Injective (lift m n b₁ b₂ x) := hy ▸ Gen.pY_injective T
    let P := fun p => penaltyTerm m n u (bond m n b₁ b₂ x p)
    have hp : Summable P ∧ ∑' p, P p ≤ A*bn n u*(U x+D*N) := by
      have hh := h₀ u hu T
      dsimp only at hh
      change Gen.pY T = _ at hy
      change (N:ℝ)*Gen.perEnergy m n T = U x at henergy
      rw [hy] at hh
      rw [← henergy]
      exact hh
    refine le_trans (ee_mono ?_) (wrapped_lower hn hm hd he hd' hu hb₀ ht hl hix hp.1 τ μ)
    have h₂ := hs.1.trans (div_le_self (by positivity) hb)
    have h₃ : ∑' p, P p ≤ A*bn n u*((L+(D+|Gen.e m n|))*N) := by
      refine hp.2.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos hA (bn_pos n hu)).le)
      linarith only [h₂,mul_le_mul_of_nonneg_left (le_abs_self (Gen.e m n)) (Nat.cast_nonneg (α := ℝ) N)]
    have h₄ := mul_le_mul_of_nonneg_left (inv_le_bn n hu) (show 0 ≤ 80*θ*a*N by positivity)
    unfold P at h₃
    rw [show 80*θ*a*N*(1/u) = 80*θ*a*N/u by ring] at h₄
    unfold a U H at *
    linarith only [mul_le_mul_of_nonneg_left h₃ hb₀.le,mul_le_mul_of_nonneg_left h₄ hb₀.le]
  rw [indicator_of_notMem hs,mul_zero]
  exact zero_le

end LJ.Exp.Finite.Exact
