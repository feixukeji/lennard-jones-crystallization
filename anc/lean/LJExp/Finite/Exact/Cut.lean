import LJExp.Finite.Exact.Local
import LJExp.Finite.RewardBand

/-!
# Rewarded low bands and products of local grand integrals

Apply the exponential inequality in the grid shift at each configuration,
then Tonelli. This retains the full reward on the band. No assertion about
the local counts under a rewarded law is needed.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site EF HexS im cI)
open LowStatement (confs)
open Pinned (ee ee_mono)

variable {N : ℕ} {m n ℓ β τ θ μ u s : ℝ} {Λ : Set Plane}
  {V : Plane → ℝ} {Y : Set Plane} {U H : (Fin N → Plane) → ℝ}

def cutProduct (Λ : Set Plane) (u : ℝ) (W : Finset Plane → ℝ≥0∞) :=
  ⨆ s ∈ Ico (0:ℝ) 1, ⨅ (J : Finset Site) (_ : ∀ y ∈ Λ, grid u s y ∈ J),
    ∏ j ∈ J, cI (tile Λ u s j) W

lemma loss_measurable (m n ℓ θ u : ℝ) :
    Measurable (Function.uncurry (loss m n ℓ θ u (N := N))) := by
  let X := (Fin N → Plane) × ℝ
  have hs {f g : X → Plane} (hf : Measurable f) (hg : Measurable g) :
      Measurable fun p : X => splitCost u (f p) (g p) p.2 := by
    unfold splitCost
    exact Measurable.ite (measurableSet_eq_fun (by unfold grid; fun_prop)
      (by unfold grid; fun_prop)) measurable_const measurable_const
  have hx (i : Fin N) : Measurable fun p : X => p.1 i := (measurable_pi_apply _).comp measurable_fst
  unfold Function.uncurry loss pairs
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => Measurable.mul ?_ (hs (hx i) (hx j)))
    ((Finset.measurable_fun_sum _ fun i _ => hs ((hx i).sub_const _) ((hx i).add_const _)).const_mul _)
  exact measurable_const.max (((Low.measurable_V m n).comp ((hx i).sub (hx j)).norm).neg)

lemma mean_loss (m n : ℝ) (hl : 0 < ℓ) (ht : 0 ≤ θ) (hu : 0 < u) (x : Fin N → Plane) :
    IntegrableOn (loss m n ℓ θ u x) (Ico 0 1) ∧
    (∫ s in Ico (0:ℝ) 1, loss m n ℓ θ u x s) ≤ gridLoss m n u x + θ*N*(16*ℓ/u) := by
  have h₁ : IntegrableOn (pairs (attraction m n) u x) (Ico 0 1) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_split _ _ _).const_mul _
  have h₂ (i : Fin N) : IntegrableOn (hit ℓ u (x i)) (Ico 0 1) := integrable_split _ _ _
  have h₃ : IntegrableOn (fun s => ∑ i, hit ℓ u (x i) s) (Ico 0 1) :=
    integrable_finsetSum _ fun i _ => h₂ i
  refine ⟨h₁.fun_add (h₃.const_mul _),?_⟩
  unfold loss gridLoss
  rw [integral_add h₁ (h₃.const_mul _),integral_const_mul,integral_finsetSum _ fun i _ => h₂ i,
    mul_assoc θ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht)
  refine (Finset.sum_le_sum fun i _ => hit_mean hl hu (x i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma average_exp {F : ℝ → ℝ} {A : ℝ}
    (hi : IntegrableOn F (Ico 0 1)) (hF : (∫ s in Ico (0:ℝ) 1, F s) ≤ A) (w : ℝ) (hb : 0 < β) :
    ee (w-β*A) ≤ ∫⁻ s in Ico (0:ℝ) 1, ee (w-β*F s) := by
  let f := fun s => Real.exp (w-β*A) * ((1+β*A)-β*F s)
  have hc : IntegrableOn (fun _ : ℝ => 1+β*A) (Ico 0 1) :=
    integrableOn_const measure_Ico_lt_top.ne
  have hf : IntegrableOn f (Ico 0 1) := (hc.sub' (hi.const_mul _)).const_mul _
  have he : Real.exp (w-β*A) ≤ ∫ s in Ico (0:ℝ) 1, f s := by
    unfold f
    rw [integral_const_mul,integral_sub hc (hi.const_mul _),integral_const_mul,setIntegral_const,
      Real.volume_real_Ico_of_le zero_le_one,sub_zero,one_smul]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (by
      linarith only [mul_le_mul_of_nonneg_left hF hb.le])
  have hp : IntegrableOn (fun s => max (f s) 0) (Ico 0 1) := hf.pos_part
  refine (ENNReal.ofReal_le_ofReal (he.trans
    (integral_mono hf hp (fun _ => le_max_left _ _)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => le_max_right _ _)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (show 1+β*A-β*F s ≤ Real.exp (β*A-β*F s) by
    linarith only [Real.add_one_le_exp (β*A-β*F s)]) (Real.exp_pos (w-β*A)).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

private lemma fixed_grid (hn : 2 < n) (hm : n < m) (hb : 0 < β) (ht : 0 ≤ θ)
    (hl : 0 < ℓ) (hu : 0 < u) (hΛ : MeasurableSet Λ) (hvol : volume Λ ≠ ⊤)
    {A : ℝ} (hV : ∀ z, -A ≤ V z) (hs : s ∈ Ico (0:ℝ) 1)
    (hscore : ∀ᵐ x ∂volume.restrict (confs Λ N),
      μ*N + (-β*U x + θ*β*H x) ≤ score m n β ℓ τ θ μ Y V (im x)) :
    (N.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x in confs Λ N,
      ee (μ*N + (-β*U x + θ*β*H x) - β*loss m n ℓ θ u x s)) ≤
      cutProduct Λ u (localWeight m n β ℓ τ θ μ Y V) := by
  refine le_trans ?_ (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
  refine le_iInf fun J => le_iInf fun hJ => ?_
  let D := tile Λ u s
  let W := localWeight m n β ℓ τ θ μ Y V
  let F := fun X : Finset Plane => ∏ j ∈ J, W (X.filter (· ∈ D j))
  have he : (⋃ j ∈ J, D j) = Λ := by
    refine Subset.antisymm (iUnion₂_subset fun j _ y hy => hy.1)
      (fun y hy => mem_iUnion₂.mpr ⟨_,hJ y hy,hy,rfl⟩)
  have hd : (↑J : Set Site).PairwiseDisjoint D := fun i _ j _ hij =>
    disjoint_left.mpr fun _ hx hy => hij (hx.2.symm.trans hy.2)
  obtain ⟨B,hB,hB',hw⟩ := weight_le hn hm hb ht hV Y ℓ τ μ
  have hprod := Low.cI_prod_le J (D := D) (F := fun _ => W)
    (fun _ _ => tile_measurable hΛ _ _ _) (fun _ _ => ne_top_of_le_ne_top hvol
      (measure_mono fun _ hx => hx.1)) hd hB hB' (fun _ _ => hw)
  rw [he] at hprod
  refine le_trans ?_ (le_trans (ENNReal.le_tsum (f := fun j : ℕ =>
    (j.factorial:ℝ≥0∞)⁻¹ * Low.cT (Fin j) Λ F) N) hprod)
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [hscore,ae_restrict_of_ae Low.ae_injective,
    ae_restrict_mem (Low.measurableSet_pi hΛ)] with x hx hi hxΛ
  have h := (sub_le_sub hx le_rfl).trans (split_score m n τ μ ht hb hl hu Y V hi hxΛ hJ)
  refine (ee_mono h).trans_eq ?_
  unfold F W localWeight D ee
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

theorem averaged_cut (hn : 2 < n) (hm : n < m)
    (hΛ : MeasurableSet Λ) (hvol : volume Λ ≠ ⊤) (hU : Measurable U) (hH : Measurable H)
    (hb : 0 < β) (ht : 0 ≤ θ) (hl : 0 < ℓ) (hu : 1 ≤ u) :
    ∀ (τ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ), (∃ A : ℝ, ∀ x, -A ≤ V x) →
    (∀ᵐ x ∂volume.restrict (confs Λ N),
      μ*N + (-β*U x + θ*β*H x) ≤ score m n β ℓ τ θ μ Y V (im x)) →
      (N.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x in confs Λ N,
        ee (μ*N + (-β*U x + θ*β*H x) - β*(gridLoss m n u x + θ*N*(16*ℓ/u)))) ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ Y V) := by
  intro τ μ Y V hV hscore
  obtain ⟨A,hA⟩ := hV
  let P := cutProduct Λ u (localWeight m n β ℓ τ θ μ Y V)
  let w := fun x => μ*N + (-β*U x + θ*β*H x)
  let g := fun x s => ee (w x - β*loss m n ℓ θ u x s)
  have hg : Measurable (Function.uncurry g) := by
    have hw : Measurable w := ((hU.const_mul _).add (hH.const_mul _)).const_add _
    exact (((hw.comp measurable_fst).sub ((loss_measurable m n ℓ θ u).const_mul β)).exp.ennreal_ofReal)
  have hp : ((N.factorial:ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ∫⁻ s in Ico (0:ℝ) 1, g x s) ≤ P := by
    rw [lintegral_lintegral_swap hg.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.factorial_ne_zero))]
    refine (setLIntegral_mono' measurableSet_Ico (fun s hs =>
      fixed_grid hn hm hb ht hl (zero_lt_one.trans_le hu) hΛ hvol hA hs hscore)).trans_eq ?_
    rw [setLIntegral_const,Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one]
  refine le_trans (mul_le_mul_right (lintegral_mono fun x => ?_) _) hp
  obtain ⟨hi,hmean⟩ := mean_loss m n hl ht (zero_lt_one.trans_le hu) x
  exact average_exp hi hmean (w x) hb

/-- Product bound on an arbitrary restriction of the low mobile-energy
band. The product is of unordered local grand integrals on the actual
intersections with the container. -/
theorem cut_reward (hn : 2 < n) (hm : n < m) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {N : ℕ} {Λ : Set Plane}, MeasurableSet Λ → volume Λ ≠ ⊤ →
    ∀ {U H : (Fin N → Plane) → ℝ}, Measurable U → Measurable H →
    ∀ {β θ ℓ u : ℝ}, 0 < β → 0 ≤ θ → 0 < ℓ → 1 ≤ u →
    ∀ (τ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ), (∃ A : ℝ, ∀ x, -A ≤ V x) →
    (∀ᵐ x ∂volume.restrict (confs Λ N),
      μ*N + (-β*U x + θ*β*H x) ≤ score m n β ℓ τ θ μ Y V (im x)) →
    ∀ (E : ℝ) (s : Set (Fin N → Plane)),
      (∀ x ∈ s, Gen.energy m n x ≤ E*N) →
      ee (μ*N - β*(C*(E+D)+16*θ*ℓ)*N*bn n u) * rewardOn β θ Λ U H s ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ Y V) := by
  obtain ⟨C,D,hC,hD,h⟩ := gridLoss_bound hn hm
  refine ⟨C,D,hC,hD,?_⟩
  intro N Λ hΛ hvol U H hU hH β θ ℓ u hb ht hl hu τ μ Y V hV hscore E S hE
  have hp := averaged_cut hn hm hΛ hvol hU hH hb ht hl hu τ μ Y V hV hscore
  rw [rewardOn,mul_left_comm,← lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine le_trans (mul_le_mul_right (lintegral_mono_ae ?_) _) hp
  filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs]
    let R := (C*(E+D)+16*θ*ℓ)*N*bn n u
    have h₁ : gridLoss m n u x + θ*N*(16*ℓ/u) ≤ R := by
      have he := (h u hu N x hx).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hE x hs) le_rfl) (mul_pos hC (bn_pos _ hu)).le)
      have h₂ := mul_le_mul_of_nonneg_left (inv_le_bn n hu)
        (show 0 ≤ θ*N*(16*ℓ) by positivity)
      rw [show 16*ℓ/u = (16*ℓ)*(1/u) by ring]
      unfold R; linarith only [he,h₂]
    change ee _ * ee _ ≤ _
    rw [← ee_add]
    apply ee_mono
    unfold R at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hb.le]
  rw [indicator_of_notMem hs,mul_zero]
  exact zero_le

end LJ.Exp.Finite.Exact
