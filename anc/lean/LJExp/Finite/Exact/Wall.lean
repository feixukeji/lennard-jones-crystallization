import LJExp.Finite.Exact.Frozen
import LJExp.Finite.WallAll

/-! # Slightly compressing the reference sites at a hard wall

Keep the physical displacements unchanged. Their Jacobian is one, and
the change of interaction is summable because the original configuration
already has a relative separation bound. Scaling the container first
makes the site construction uniform over all feasible spacings.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal Pointwise
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site sites HF)
open Local (HardBox)

variable {S : Finset Site} {Λ : Set Plane} {N : ℕ} {a b ℓ k ρ r κ m n t : ℝ}

lemma scale_hard (hr : 0 < r) (hr' : r ≤ 1) (h : HardBox ρ k N Λ) :
    HardBox (ρ/r^2) k N (r • Λ) := by
  refine ⟨h.compact.smul r,h.convex.smul r,?_,?_⟩
  · rw [Measure.addHaar_smul_of_nonneg volume hr.le,finrank_euclideanSpace_fin,h.area,
      ← ENNReal.ofReal_mul (by positivity),div_div_eq_mul_div]
    congr 1; ring
  have he : r • frontier Λ = frontier (r • Λ) :=
    (Homeomorph.smulOfNeZero r hr.ne').image_frontier Λ
  rw [← he,Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne',NNReal.rpow_one]
  have h₁ : ‖r‖₊ ≤ 1 := by exact_mod_cast (show ‖r‖ ≤ 1 by rw [Real.norm_of_nonneg hr.le]; exact hr')
  exact (smul_le_smul_of_nonneg_right h₁ zero_le).trans (by rw [one_smul]; exact h.perimeter)

lemma variable_sites (ha : 0 < a) (hk : 0 < k) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ᶠ N : ℕ in atTop,
      c/√N ≤ 1/4 ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ ρ : ℝ, 0 < ρ → √3/2*ℓ^2 ≤ 1/ρ →
      ∀ Λ : Set Plane, HardBox ρ k N Λ → ∃ (τ : Plane) (S : Finset Site),
        S.card = N ∧ (∀ i ∈ S, Metric.closedBall (τ + triPoint (ℓ*(1-c/√N)) i) (ℓ/4) ⊆ Λ) ∧
        (Gen.exits S (1,0):ℝ) ≤ L*√N ∧ (Gen.exits S (0,1):ℝ) ≤ L*√N := by
  obtain ⟨c,L,hc,hL,h⟩ := hard_sites ha hk
  refine ⟨c,L,hc,hL,?_⟩
  filter_upwards [h,Low.sqrt_small c (by norm_num : (0:ℝ) < 1/4),eventually_ge_atTop 1]
    with N hN h₁ hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨?_,?_⟩
  · rw [div_le_iff₀ hs]
    exact le_of_mul_le_mul_right (by rw [mul_assoc,Real.mul_self_sqrt hp.le]; exact h₁) hs
  intro ℓ hl ρ hρ hd Λ hΛ
  have hl' := ha.trans_le hl
  let r := a/ℓ
  have hr : 0 < r := div_pos ha hl'
  have hr' : r ≤ 1 := (div_le_one hl').mpr hl
  have he : r * ℓ = a := div_mul_cancel₀ _ hl'.ne'
  have h₂ : √3/2*a^2 ≤ 1/(ρ/r^2) := by
    rw [div_div_eq_mul_div,one_mul]
    have h₃ := mul_le_mul_of_nonneg_left hd (sq_nonneg r)
    rw [← mul_div_assoc,mul_one] at h₃
    rw [← he,mul_pow]
    linarith only [h₃]
  obtain ⟨τ,U,hU,-,hball,hx,hy⟩ := hN.2 _ (by positivity) h₂ _ (scale_hard hr hr' hΛ)
  refine ⟨r⁻¹ • τ,U,hU,fun i hi => ?_,hx,hy⟩
  have h₃ := Set.smul_set_mono (a := r⁻¹) (hball i hi)
  rw [inv_smul_smul₀ hr.ne',smul_closedBall' (inv_ne_zero hr.ne'),smul_add,← Low.triPoint_scale,
    ← mul_assoc,show r⁻¹*a = ℓ by rw [← he,inv_mul_cancel_left₀ hr.ne'],
    Real.norm_of_nonneg (by positivity),← mul_div_assoc,show r⁻¹*a = ℓ by
      rw [← he,inv_mul_cancel_left₀ hr.ne']] at h₃
  exact h₃

lemma compressed_safe (hl : 0 < ℓ) (hb : ℓ/2 ≤ b) (hk : 0 < κ)
    {v : S → Plane} (hv : v ∈ safe κ ℓ ∅ S) : v ∈ safe (2*κ) b ∅ S := by
  have hb' : 0 < b := by linarith
  have h (p : Site) : ‖triPoint ℓ p‖ ≤ 2*‖triPoint b p‖ := by
    rw [Gen.triPoint_one_norm _ hl,Gen.triPoint_one_norm _ hb',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨fun i j => (hv.1 i j).trans ?_,fun i q hq => (hv.2.1 i q hq).trans ?_,fun _ he => he.elim⟩
  · linarith only [mul_le_mul_of_nonneg_left (h (i.val-j.val)) hk.le]
  · linarith only [mul_le_mul_of_nonneg_left (h (i.val-q)) hk.le]

/-- A point four displacements ahead is close to a lattice site. If this
site is present, convexity interpolates back to the required point. -/
lemma wall_fit (hb : 0 < b) (hk : κ ≤ 1/200) (hΛ : Convex ℝ Λ) {τ : Plane}
    (hball : ∀ p ∈ S, Metric.closedBall (τ + triPoint b p) (b/4) ⊆ Λ)
    (v : S → Plane) (hv : v ∈ safe κ b ∅ S) (i : S) :
    (ref b τ S + v) i ∈ Λ := by
  let z := triPoint b i.val
  obtain ⟨p,hp⟩ := Low.exists_near hb (z + (4:ℝ) • v i)
  let w := z + (4:ℝ) • v i - triPoint b p
  change ‖w‖ ≤ 2/3 * b at hp
  change τ+z+v i ∈ Λ
  by_cases hs : p ∈ S
  · have h₁ : τ+z+(1/3:ℝ) • w ∈ Λ := by
      refine hball _ i.2 (mem_closedBall_iff_norm.mpr ?_)
      change ‖τ+z+(1/3:ℝ) • w-(τ+z)‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith
    have h₂ : τ+triPoint b p ∈ Λ := hball _ hs (Metric.mem_closedBall_self (by positivity))
    have he : (3/4:ℝ) • (τ+z+(1/3:ℝ) • w) + (1/4:ℝ) • (τ+triPoint b p) = τ+z+v i :=
      by unfold w; module
    rw [← he]
    exact hΛ h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  refine hball _ i.2 (mem_closedBall_iff_norm.mpr ?_)
  change ‖τ+z+v i-(τ+z)‖ ≤ _
  rw [add_sub_cancel_left]
  have h₁ := (hv.2.1 i p (Or.inl hs)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h₂ := norm_sub_le w ((4:ℝ) • v i)
  rw [show w - (4:ℝ) • v i = triPoint b (i.val-p)
    by rw [Low.triPoint_sub']; unfold w z; abel,norm_smul,Real.norm_of_nonneg (by norm_num)] at h₂
  linarith

private lemma varying_power {p : ℝ} (hp : 2 < p) (ha : 0 < a) :
    ∃ g : Site → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧
      ∀ (i : Site), i ≠ 0 → ∀ (r s δ : ℝ), ‖triPoint a i‖ ≤ r →
      |s-r| ≤ δ*r → δ ≤ 3/4 → |s^(-p) - r^(-p)| ≤ δ*g i := by
  obtain ⟨C,hC,h⟩ := power_relative (by linarith : 0 < p)
  refine ⟨fun i => C*a^(-p)*‖triPoint 1 i‖^(-p),
    Low.summable_of_nz ((Gen.summable_Z hp).mul_left _),fun _ => by positivity,?_⟩
  intro i hi r s δ hr hs hδ
  have hv := ha.trans_le (Low.norm_triPoint_pos ha hi)
  have h₁ := Real.rpow_le_rpow_of_nonpos hv hr (show -p ≤ 0 by linarith)
  have h₂ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) (hv.trans_le hr)
  rw [Gen.triPoint_one_norm _ ha,Real.mul_rpow ha.le (norm_nonneg _)] at h₁
  exact (h _ _ _ (hv.trans_le hr) hs hδ).trans ((mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hC h₂)).trans_eq (by ring))

theorem wall_energy (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, 2*a ≤ ℓ → ∀ κ : ℝ, κ ≤ 1/200 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ∀ τ : Plane, ∀ S : Finset Site, ∀ v ∈ safe κ ℓ ∅ S,
    HF m n (ref (ℓ*(1-t)) τ S + v) ≤ HF m n (sites ℓ S + v) + K*S.card*t := by
  obtain ⟨f,hf,hf₀,hf'⟩ := varying_power (hn.trans hm) ha
  obtain ⟨g,hg,hg₀,hg'⟩ := varying_power hn ha
  let G := fun i => (n*f i + m*g i)/(m-n)
  have hs : Summable G := ((hf.mul_left n).add (hg.mul_left m)).div_const _
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hmn := sub_pos.mpr hm
  have hG (i) : 0 ≤ G i := by have := hf₀ i; have := hg₀ i; unfold G; positivity
  refine ⟨∑' i, G i,tsum_nonneg hG,?_⟩
  intro ℓ hℓ κ hk t ht ht' τ S v hv
  let x := sites ℓ S + v
  let y := ref (ℓ*(1-t)) τ S + v
  have hl : 0 < ℓ := by linarith
  have hpair (i j : S) : Gen.V m n ‖y i-y j‖ ≤ Gen.V m n ‖x i-x j‖ + 2*t*G (i.val-j.val) := by
    by_cases h : i = j
    · rw [h,sub_self,sub_self]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hG _))
    have hd : i.val-j.val ≠ 0 := sub_ne_zero.mpr fun e => h (Subtype.ext e)
    have hr := safe_distance hl (by linarith : κ ≤ 1/100) ha hℓ hv i j
    have he : y i-y j - (x i-x j) = (-t) • triPoint ℓ (i.val-j.val) := by
      have h₁ (p) : triPoint (ℓ*(1-t)) p = (1-t) • triPoint ℓ p := by
        rw [← Low.triPoint_scale,mul_comm]
      simp only [y,x,sites,ref,h₁,Pi.add_apply,Low.triPoint_sub']; module
    have hd' : |‖y i-y j‖-‖x i-x j‖| ≤ 2*t*‖x i-x j‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [he,norm_smul,norm_neg,Real.norm_of_nonneg ht]
      have h₁ := norm_sub_le (x i-x j) (v i-v j)
      rw [show x i-x j-(v i-v j) = triPoint ℓ (i.val-j.val)
        by rw [Low.triPoint_sub']; simp only [x,sites,Pi.add_apply]; abel] at h₁
      have h₂ := (hv.1 i j).trans (mul_le_mul_of_nonneg_right
        (show 2*κ ≤ 1/2 by linarith) (norm_nonneg _))
      rw [mul_comm (2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp
      (hf' _ hd _ _ _ hr hd' (by linarith))).2 hn'.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp
      (hg' _ hd _ _ _ hr hd' (by linarith))).1 hm'.le
    unfold Gen.V G
    rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hmn]
    linarith only [h₁,h₂]
  have hrow (i : S) : ∑ j, Gen.V m n ‖y i-y j‖ ≤
      (∑ j, Gen.V m n ‖x i-x j‖) + 2*t*∑' d, G d := by
    refine (Finset.sum_le_sum fun j _ => hpair i j).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Low.tsum_site_sub G i.val,Finset.sum_coe_sort S fun j => G (i.val-j)]
    exact ((Equiv.subLeft i.val).summable_iff.mpr hs).sum_le_tsum S fun _ _ => hG _
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at h₁
  change HF m n y ≤ HF m n x + _
  unfold HF; linarith only [h₁]

end LJ.Exp.Finite.Exact
