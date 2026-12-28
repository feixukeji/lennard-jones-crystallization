import LJExp.Finite.Compression
import LJExp.Finite.Hard

/-!
# A uniform finite-volume estimate with frozen sites

Only the open discs in `Local.FrozenBox` are used. We do not assume the
closed discs in `LowStatement.FrozenBox` or the containment of whole cells.
-/

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace LJ.Exp.Finite

open Low (Site HB sites Ens LZ)
open LowStatement (confs mean)
open Local (FrozenBox withFrozen)

variable {m n a ℓ β R ε tp : ℝ} {S : Finset Site} {Λ : Set Plane}

lemma frozen_ae (hℓ : 0 < ℓ) (hmΛ : MeasurableSet Λ) (hΛ : FrozenBox ℓ S Λ) :
    ∀ᵐ x ∂volume.restrict (confs Λ S.card), Function.Injective (withFrozen ℓ S x) := by
  have hmΩ : MeasurableSet (confs Λ S.card) := Low.measurableSet_pi hmΛ
  filter_upwards [ae_restrict_of_ae Low.ae_injective, ae_restrict_mem hmΩ] with x hx hxΛ
  exact Low.elim_injective hℓ S hx fun i => (Low.mem_voronoiUnion S).mpr (hΛ.2 _ (hxΛ i))

lemma frozen_ensemble (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (hle : ℓ ≤ Gen.spacing m n)
    (hS : S.Nonempty) (hmΛ : MeasurableSet Λ) (hΛ : FrozenBox ℓ S Λ) :
    Ens Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) ∧
      volume Λ ≤ ENNReal.ofReal (π * Gen.spacing m n ^ 2 * S.card) := by
  have hv : volume Λ ≤ ENNReal.ofReal (π * Gen.spacing m n ^ 2 * S.card) := by
    have hsub : Λ ⊆ LowStatement.voronoiUnion ℓ S :=
      fun _ hz => (Low.mem_voronoiUnion S).mpr (hΛ.2 _ hz)
    refine (measure_mono hsub).trans ((Low.volume_voronoiUnion hℓ S).trans ?_)
    rw [Local.volume_disc hℓ.le, ENNReal.toReal_ofReal (by positivity), mul_comm (S.card : ℝ)]
    gcongr
  refine ⟨⟨hmΛ, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv, ?_,
    Low.measurable_HB hn hm hℓ S, 0, ?_⟩, hv⟩
  · obtain ⟨p, hp⟩ := hS
    exact ((Metric.measure_ball_pos volume _ (show 0 < ℓ / 100 by positivity)).trans_le
      (measure_mono (hΛ.1 p hp))).ne'
  · filter_upwards [frozen_ae hℓ hmΛ hΛ] with x hx
    rw [sub_zero]
    exact sub_nonneg.mp (frozenCost_nonneg hn hm hℓ hle hx)

theorem frozen_motion (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site,
      ∀ ω : ℝ, 0 ≤ ω → ω ≤ a / 8 → ∀ v : S → Plane, (∀ i, ‖v i‖ ≤ ω) →
      HB m n ℓ S (sites ℓ S + v) - HB m n ℓ S (sites ℓ S) ≤ S.card * (D * ω) := by
  obtain ⟨g, hg, hg0, h⟩ := bond_kernel hn hm ha
  let G := ∑' d, g d
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨3 * G / a, by positivity, fun ℓ hℓ S ω hw hw' v hv => ?_⟩
  let δ := 2 * ω / a
  have hl := ha.trans_le hℓ
  have hδ : δ ≤ 3 / 4 := (div_le_iff₀ ha).mpr (by linarith)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  let x := sites ℓ S
  let y := x + v
  have hp : ∀ (i : S) (p : Site), i.1 ≠ p → ∀ z : Plane, ‖z‖ ≤ ω →
      Gen.V m n ‖y i - (triPoint ℓ p + z)‖ ≤
        Gen.V m n ‖x i - triPoint ℓ p‖ + δ * g (i.1 - p) := by
    intro i p hip z hz
    have hd := sub_ne_zero.mpr hip
    have he : y i - (triPoint ℓ p + z) = triPoint ℓ (i.1 - p) + (v i - z) := by
      simp only [y, x, sites, Pi.add_apply, Low.triPoint_sub']; abel
    rw [he, show x i - triPoint ℓ p = triPoint ℓ (i.1 - p) from (Low.triPoint_sub' _ _ _).symm]
    refine h ℓ hℓ _ hd _ δ ?_ hδ
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    have hd' := hℓ.trans (Low.norm_triPoint_pos hl hd)
    have h2 := mul_le_mul_of_nonneg_left hd' hδ0
    rw [show δ * a = 2 * ω from div_mul_cancel₀ _ ha.ne'] at h2
    exact (norm_sub_le _ _).trans (by linarith [hv i])
  have hrow : ∀ i : S, ∑ j : S, Gen.V m n ‖y i - y j‖ ≤
      (∑ j : S, Gen.V m n ‖x i - x j‖) + δ * G := by
    intro i
    have hj : ∀ j : S, Gen.V m n ‖y i - y j‖ ≤
        Gen.V m n ‖x i - x j‖ + δ * g (i.1 - j.1) := by
      intro j
      by_cases hij : i = j
      · rw [hij, sub_self, sub_self]
        exact le_add_of_nonneg_right (mul_nonneg hδ0 (hg0 _))
      exact hp i j.1 (fun e => hij (Subtype.ext e)) (v j) (hv j)
    refine (Finset.sum_le_sum (fun j _ => hj j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hδ0)
    rw [show G = ∑' q, g (i.1 - q) from (Low.tsum_site_sub g _).symm,
      Finset.sum_coe_sort S fun j => g (i.1 - j)]
    exact ((Equiv.subLeft i.1).summable_iff.mpr hg).sum_le_tsum S fun _ _ => hg0 _
  let F := fun (z : S → Plane) (i : S) (p : {p : Site // p ∉ S}) =>
    Gen.V m n ‖z i - triPoint ℓ p.1‖
  have hout : ∀ i : S, ∑' p, F y i p ≤ (∑' p, F x i p) + δ * G := by
    intro i
    have hs : Summable fun q => g (i.1 - q) := (Equiv.subLeft _).summable_iff.mpr hg
    have hsx : Summable (F x i) := (Low.summable_V hn hm hl (x i)).subtype _
    have hsy : Summable (F y i) := (Low.summable_V hn hm hl (y i)).subtype _
    have ht : (∑' p : {p : Site // p ∉ S}, g (i.1 - p.1)) ≤ G := by
      rw [Low.tsum_notMem hs S, Low.tsum_site_sub g]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => hg0 _)
    have hs' : Summable fun p : {p : Site // p ∉ S} => g (i.1 - p.1) := hs.subtype _
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hδ0))
    rw [← tsum_mul_left, ← hsx.tsum_add (hs'.mul_left δ)]
    refine hsy.tsum_le_tsum (fun p => ?_) (hsx.add (hs'.mul_left δ))
    have h1 := hp i p.1 (fun e => p.2 (e ▸ i.2)) 0 (by simpa using hw)
    rw [add_zero] at h1
    exact h1
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hout i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1 h2
  change HB m n ℓ S y - HB m n ℓ S x ≤ _
  rw [show S.card * (3 * G / a * ω) = 3 / 2 * S.card * (δ * G) by unfold δ; ring]
  unfold F at h2
  unfold HB
  linarith only [h1, h2]

theorem frozen_trial (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ℓ ≤ Gen.spacing m n →
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ → FrozenBox ℓ S Λ →
    ∀ β : ℝ, 0 < β → β⁻¹ ≤ a / 200 →
      mean β Λ (HB m n ℓ S) (frozenCost m n ℓ S) ≤
        S.card * (D * β⁻¹ + (π * Gen.spacing m n ^ 2 + 1 + 2 * Real.log β) / β) := by
  obtain ⟨D, hD, h⟩ := frozen_motion hn hm ha
  refine ⟨D, hD, fun ℓ hℓ hle S hS Λ hmΛ hΛ β hb hw => ?_⟩
  have hl := ha.trans_le hℓ
  obtain ⟨he, hv⟩ := frozen_ensemble hn hm hl hle hS hmΛ hΛ
  refine excess_mean he (by have := Gen.spacing_pos hn hm; positivity) hv hb (he.le_LZ hb.le ?_)
  let c := HB m n ℓ S (sites ℓ S)
  have hc : Fintype.card S = S.card := Fintype.card_coe _
  have h1 := discs_lower (Λ := Λ) hb hc (HB m n ℓ S) (sites ℓ S)
    (fun σ x => Low.HB_comp _ _ _ _ σ x)
    (fun i u hu => hΛ.1 i.1 i.2 (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, sites, add_sub_cancel_left]; linarith)))
    (fun i j hij => by
      unfold sites
      rw [← Low.triPoint_sub']
      exact lt_of_lt_of_le (by linarith : 2 * β⁻¹ < ℓ)
        (Low.norm_triPoint_pos hl (sub_ne_zero.mpr fun e => hij (Subtype.ext e))))
    (h ℓ hℓ S _ (by positivity) (by linarith))
  have e := Low.lint_equiv (Fintype.equivOfCardEq (hc.trans (Fintype.card_fin S.card).symm))
    Λ (fun x : Fin S.card → Plane => ENNReal.ofReal (Real.exp (-β * (HB m n ℓ S x - c))))
  simp only [Low.HB_comp] at e
  rw [← e] at h1
  exact h1

theorem frozen_uniform (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
    FrozenBox (ell m n t) S Λ →
      canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S)
        (frozenDef m n (ell m n t) R ε S) ≤ C * thermal β := by
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (by linarith)
  obtain ⟨K, hK, h⟩ := static_frozen hn hm hR hε
  obtain ⟨D, hD, htrial⟩ := frozen_trial hn hm ha
  refine ⟨K * (D + (π * Gen.spacing m n ^ 2 + 2)), max 1 (200 / a), by positivity,
    le_max_left _ _, fun β hβ t ht S hS Λ hmΛ hΛ => ?_⟩
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  have hw : β⁻¹ ≤ a / 200 := by
    rw [inv_le_iff_one_le_mul₀ hb0]
    linarith [(div_le_iff₀ ha).mp ((le_max_right _ _).trans hβ)]
  let ℓ := ell m n t
  have hl : a ≤ ℓ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le
  have hℓ := ha.trans_le hl
  have hle := ell_le hn hm ht.1
  have he := (frozen_ensemble hn hm hℓ hle hS hmΛ hΛ).1
  have heq : frozenE m n ℓ S (N := S.card) = HB m n ℓ S := by
    funext x
    rw [frozenE, ← Low.HF_energy hn hm]
    rfl
  rw [heq]
  refine (defects_of_excess he hb0 (Finset.card_pos.mpr hS) hK.le
    (fun x => by unfold frozenDef; positivity) ?_ (htrial ℓ hl hle S hS Λ hmΛ hΛ β hb0 hw)).trans ?_
  · filter_upwards [frozen_ae hℓ hmΛ hΛ] with x hx
    exact h ℓ hℓ hle S x hx
  rw [mul_assoc K, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (inv_le_thermal hb) hD)
    (thermal_bound (by positivity) hb)) hK.le

/-- No incomplete-cell term is needed in this regime. -/
theorem frozen_geometric (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, MeasurableSet Λ →
    FrozenBox (ell m n t) S Λ → ∀ u : ℝ, 1 ≤ u →
    thermal β ≤ bn n u + u ^ 2 * bdry S / S.card →
      canonMean β Λ (N := S.card) (frozenE m n (ell m n t) S)
        (frozenDef m n (ell m n t) R ε S) ≤ C * (bn n u + u ^ 2 * bdry S / S.card) := by
  obtain ⟨C, β₀, hC, hb, h⟩ := frozen_uniform hn hm htp hR hε
  exact ⟨C, β₀, hC, by linarith, fun β hβ t ht S hS Λ hmΛ hΛ _ _ he =>
    (h β hβ t ht S hS Λ hmΛ hΛ).trans (mul_le_mul_of_nonneg_left he hC.le)⟩

end LJ.Exp.Finite
