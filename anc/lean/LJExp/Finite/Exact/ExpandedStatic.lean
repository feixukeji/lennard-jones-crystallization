import LJExp.Finite.Exact.Expansion

/-! # Paying the word, the reward, and the deleted interactions in expansion -/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Exp.Comparison (keptArea strainCost removedCost)

variable {m n t β L b : ℝ} {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {z : c.Space}

lemma left_interval {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (1:ℝ), P t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ t ∈ Icc (1-η) 1, P t := by
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (ε/2) (1/2),by positivity,min_le_right _ _,fun t ht => hs ?_⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith [ht.1,min_le_left (ε/2) (1/2)]

lemma coefficient_neg (hn : 2 < n) (hm : n < m) (ht : 0 < t) (ht' : t ≤ 1) :
    |Gen.e m n| * n*(t^(m/n)-t)/(m-n) ≤ 0 := by
  have hn' : 0 < n := by linarith
  have h : t^(m/n) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht' ((one_le_div hn').mpr hm.le)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr h)) (sub_nonneg.mpr hm.le)

theorem expanded_static (hn : 2 < n) (hm : n < m) (p : Geometry)
    (hq : p.q ≤ 1/10000) (hr : 12 ≤ p.r) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ {β t L : ℝ}, t ∈ Icc (1-η) 1 →
    ∀ {N : ℕ} {c : Fiber N} {z : c.Space},
      let d := canonical m n β t L
      c.Facts d p → z ∈ c.sites d p →
      3/4 * excess c d p ≤ Gen.energy m n (c.Y d p) - muT m n t*N +
        gT m n t*keptArea c d p z := by
  obtain ⟨C,hC,h⟩ := mean_power hn hm
  obtain ⟨H,hH,hh⟩ := cost_expanded hn hm p
  let g := fun t : ℝ => |Gen.e m n| * n*(t^(m/n)-t)/(m-n)
  have hc : ContinuousAt (fun t => t+g t*C*(1+H)) 1 := by
    unfold g
    exact continuousAt_id.add (((((continuousAt_id.rpow_const (Or.inl one_ne_zero)).sub
      continuousAt_id).const_mul _).div_const _).mul_const _ |>.mul_const _)
  obtain ⟨η,hη,hη',hu⟩ := left_interval (hc.eventually
    (lt_mem_nhds (show 3/4 < (1:ℝ)+g 1*C*(1+H) by simp [g]; norm_num)))
  refine ⟨η,hη,hη',?_⟩
  intro β t L ht N c z d f hz
  have ht₀ : 0 < t := by linarith [ht.1]
  have hl := ell_pos hn hm ht₀
  have he : 0 ≤ excess c d p := scaled_nonneg hn hm (Gen.resc_injective hl f.injective)
  have h₁ := (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) c.k)).trans (hh ht₀ f)
  have h₂ := (h ht₀ hq hr f hz).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hC.le)
  have h₃ := mul_le_mul_of_nonpos_left h₂ (coefficient_neg hn hm ht₀ ht.2)
  have h₄ := expansion_identity hn hm ht₀ (c.Y d p) (keptArea c d p z)
  rw [Low.HF_energy hn hm,Fintype.card_fin] at h₄
  rw [h₄]
  have h₅ : 3/4 < t+g t*C*(1+H) := hu t ht
  have h₆ := mul_le_mul_of_nonneg_right h₅.le he
  unfold g at h₆
  simp only [d,excess,canonical,Box.ℓ] at h₃ h₆ ⊢
  linarith only [h₃,h₆]

theorem expanded_removal (hn : 2 < n) (hm : n < m) (hb : 0 < b) (hb' : b ≤ 1/50) :
    ∃ r : ℝ, 12 ≤ r ∧ ∀ p : Geometry, p.τ₀ = b → r ≤ p.r →
    ∀ {β t L : ℝ}, 0 < t → t ≤ 1 → ∀ {N : ℕ} {c : Fiber N},
      let d := canonical m n β t L
      c.Facts d p → ∀ z ∈ c.sites d p, |removedCost m n d.ℓ p.τ₀ (fixed c.s)
        (c.X z) (c.Y d p)| ≤ excess c d p/4 := by
  obtain ⟨A,hA,h⟩ := excess_charges hn hm
  have ha := ell_pos hn hm one_pos
  obtain ⟨r,_,h₀⟩ := Comparison.removal hn hm ha (show 0 < b^2/(4*A) by positivity)
  refine ⟨max 12 r,le_max_left _ _,?_⟩
  rintro p rfl hr β t L ht ht' N c d f z hz
  have h₁ := f.atMean hz
  have h₂ := h₀ (Vibration.ell_lower hn hm ht ht') ((le_max_right _ _).trans hr)
    p.ok (Labels.Labelled.border_eq hz.2) h₁.forward
  have h₃ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁.marked) (sq_nonneg _)).trans
    ((h (ell_pos hn hm ht) f.injective).2 _ hb hb')
  refine h₂.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact h₃.trans_eq (by unfold excess; ring_nf; rfl)

end LJ.Exp.Finite.Exact
