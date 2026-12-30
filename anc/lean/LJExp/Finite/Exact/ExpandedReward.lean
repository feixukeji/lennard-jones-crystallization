import LJExp.Finite.Exact.Wide

/-! # The clipped reward below the critical density -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Exp.Comparison (strainCost keptArea removedCost)
open Pinned (ee ee_mono)

variable {m n t β L κ σ J H α B : ℝ} {N : ℕ} {p : Geometry} {χ : ℝ → ℝ}

private lemma account {k l S w E Z g e f X R U A : ℝ}
    (hb : 0 < β) (hk : 0 ≤ k) (hkS : k ≤ S) (hσ : 0 ≤ β*g+σ)
    (hl : 0 ≤ Real.log (2*B)) (hf : Real.log β - f + σ ≤ 2*Real.log (2*B))
    (hN : k+l=N) (hA : X ≤ A) (hE : 3/4*E ≤ U-(e+g)*N+g*X)
    (hz : Z ≤ l*f + σ*(X-l) + J*Real.log (2*B)*S + R +
       β*(E/4-U) - l*Real.log β)
    (hw : Real.log 2*w + 3*α*β*k + α*β*k + (J+2)*Real.log (2*B)*S ≤ β*E/2) :
    Z + α*β*k + w*Real.log 2 + 3*α*β*k ≤
      N*(f-Real.log β-β*e)+(β*g+σ)*(A-N)+R := by
  linarith only [hz,hw,mul_le_mul_of_nonneg_left hA hσ,mul_le_mul_of_nonneg_right hf hk,
    mul_le_mul_of_nonneg_left hkS hl,mul_le_mul_of_nonneg_left hE hb.le,
    congrArg (fun y => y*(f-Real.log β-σ)) hN]

def expandedPressure (m n β t σ : ℝ) (Q : Set Plane) :=
  (β*gT m n t+σ)*(rT m n t*(volume Q).toReal)

private lemma expanded_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β) (ht : 0 < t)
    (ht' : t ≤ 1) (hL : 1 ≤ L) (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hσ : 0 ≤ β*gT m n t+σ) (hf : Real.log β - fBeta m n χ κ β (ell m n t) + σ ≤ 2*Real.log (2*B))
    (ha : 0 < α) (hLB : L ≤ B) (hB : B ≤ Real.exp (α*β)) (hlog : Real.log 2 ≤ α*β)
    (hJ : 0 < J) (hH : 0 < H)
    (hsmall : (2*coefficient m n 1 p.δ*Real.log 2+3+2*(J+2)+1)*α*H ≤ 1/2)
    (hcost : ∀ {N : ℕ} {c : Fiber N}, let d := canonical m n β t L
      c.Facts d p → strainCost c d p + c.k ≤ H * excess c d p)
    (hrem : ∀ {N : ℕ} {c : Fiber N}, let d := canonical m n β t L
      c.Facts d p → ∀ z ∈ c.sites d p,
        |removedCost m n d.ℓ p.τ₀ (fixed c.s) (c.X z) (c.Y d p)| ≤ excess c d p/4)
    (hstat : ∀ {N : ℕ} {c : Fiber N} {z : c.Space}, let d := canonical m n β t L
      c.Facts d p → z ∈ c.sites d p →
      3/4*excess c d p ≤ Gen.energy m n (c.Y d p)-muT m n t*N+gT m n t*keptArea c d p z) :
    ∀ Q : Set Plane, Convex ℝ Q → MeasurableSet Q → Q ⊆ Local.square 0 L →
    let d := canonical m n β t L
    clippedSum d p.τ α (field m n χ κ β t L σ) Q ≤
      ee (expandedPressure m n β t σ Q + L) * vibrationRatio d p χ κ B J σ := by
  intro Q hQ hQm hsub d
  let R := vibrationRatio d p χ κ B J σ
  let μ := field m n χ κ β t L σ
  let P := expandedPressure m n β t σ Q
  by_cases htop : R = ⊤
  · change _ ≤ ee (P + L) * R
    rw [htop, ENNReal.mul_top (show ee (P+L) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
    exact le_top
  have hR : 0 < R.toReal := ENNReal.toReal_pos
    (one_pos.trans_le (show 1 ≤ R from le_max_left _ _)).ne' htop
  let D := Real.log R.toReal
  have hl : 0 < d.ℓ := ell_pos hn hm ht
  have hl₀ := ell_pos hn hm one_pos
  have hl₁ := aLJ_pos
  have hL₀ := zero_lt_one.trans_le hL
  have hcube : L^3 ≤ Real.exp (3*α*β) := by
    refine (pow_le_pow_left₀ hL₀.le (hLB.trans hB) 3).trans_eq ?_
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hv : volume Q ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [Local.volume_square _ hL₀.le]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have hclass {N : ℕ} (c : Fiber N) (f : c.Facts d p) {z : c.Space} (hz : z ∈ c.sites d p)
      (hx : ∀ i, c.X z i ∈ Q) :
      Real.log (c.Z d p) + α*d.β*c.k + price c.w.val + 3*α*d.β*c.k ≤ P+D-μ*N-2*N/L := by
    let e := (Fintype.equivFin (c.Survivors d p z)).symm
    have hz' := wide_kept_log (d := d) hn hm hb f hχ hk hr hz e (hrem f) htop
    have hS := Labels.strain_nonneg p.q (Gen.resc d.ℓ (c.Y d p))
    have hlen : (c.w.val.length:ℝ) ≤ coefficient m n 1 p.δ * Real.log (2*B)*strainCost c d p := by
      have h₁ : aLJ/d.ℓ*2 ≤ aLJ/ell m n 1*2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hl₁.le hl₀ (Vibration.ell_lower hn hm ht ht')) (by norm_num)
      refine f.length.trans (mul_le_mul_of_nonneg_right (mul_le_mul
        (code_mono (by positivity) h₁ p.δ) (Real.log_le_log (by positivity : 0 < 2*L)
          (by change 2*L ≤ 2*B; linarith)) (Real.log_nonneg (by linarith : 1 ≤ 2*L)) (Labels.codeConst_pos _ _).le)
        (add_nonneg (Nat.cast_nonneg _) hS))
    have hw := Comparison.absorb_code (Nat.cast_nonneg c.k) hS (Nat.cast_nonneg c.k) hH
      (coefficient_pos m n 1 p.δ) (show 0 ≤ J+2 by positivity) ha hb hB (hL.trans hLB)
      hlog hsmall hlen (hcost f)
    have hN : (c.k:ℝ)+c.l=N := by exact_mod_cast c.counts
    have hA : keptArea c d p z ≤ rT m n t * (volume Q).toReal := clipped_area hl f hz hQ hQm hv hx
    have he := hstat f hz
    unfold muT at he
    have h₁ := account hb (Nat.cast_nonneg c.k) (le_add_of_nonneg_right hS) hσ
      (Real.log_nonneg (by linarith)) hf hN hA he hz' hw
    refine h₁.trans_eq ?_
    unfold P expandedPressure μ field Comparison.siteFree D R
    ring
  have hterm (N : ℕ) : ee (μ*N) * rewarded β α Q (N := N)
      (Gen.energy m n) (failures (ell m n t) p.τ) ≤
      ENNReal.ofReal (Real.exp (P+D) * Real.exp (-(1/L))^N) := by
    let T := LowStatement.confs Q N
    let F := T.indicator (weight d p.τ α)
    have hperm (e : Equiv.Perm (Fin N)) (x) : F (Comparison.reorder e x) = F x := by
      have he : Comparison.reorder e x ∈ T ↔ x ∈ T :=
        ⟨fun h i => by simpa [Comparison.reorder] using h (e.symm i),fun h i => h (e i)⟩
      simp only [F,indicator,he,weight,failures_perm]
      rw [Comparison.energy_perm (m := d.m) (n := d.n) hn hm]
    have hslices : Comparison.Slices F L (3*α*β) (P+D-μ*N-2*N/L) := by
      refine wide_slices hn hm hb hL ht p fun c f => ?_
      by_cases hex : ∃ z ∈ c.sites d p, c.X z ∈ T
      · obtain ⟨z,hz,hx⟩ := hex
        exact le_trans (lintegral_mono fun z => indicator_le_self T _ (c.X z))
          (class_integral (d := d) hb ha f (hclass c f hz hx))
      push Not at hex
      refine le_trans (setLIntegral_mono' f.law.measurable (g := fun _ => 0) ?_) (by simp)
      intro z hz
      rw [show F (c.X z) = 0 from indicator_of_notMem (hex z hz) _]
    have h₁ := Comparison.sum_fixed_exp hperm hL₀ hcube hslices
    have hT : T ⊆ {x | ∀ i, x i ∈ Local.square 0 L} := fun _ hx i => hsub (hx i)
    unfold F at h₁
    rw [setLIntegral_indicator (show MeasurableSet T from Low.measurableSet_pi hQm),
      inter_eq_self_of_subset_left hT] at h₁
    refine le_trans (mul_le_mul_right h₁ (ee (μ*N))) ?_
    rw [ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,
      show μ*N+(P+D-μ*N) = P+D by ring]
  refine (ENNReal.tsum_le_tsum hterm).trans ((Comparison.geom_le hL₀).trans_eq ?_)
  rw [add_right_comm P D L]
  change ee (P+L+D) = ee (P+L) * R
  rw [ee_add,show ee D = R by unfold ee D; rw [Real.exp_log hR,ENNReal.ofReal_toReal htop]]

theorem expanded_reward (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 12 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → p.q ≤ 1/10000 → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ η α₀ : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Icc (1-η) 1, ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) →
    ∀ σ ∈ Icc 0 J, 0 ≤ β*gT m n t+σ →
    ∀ Q : Set Plane, Convex ℝ Q → MeasurableSet Q → Q ⊆ Local.square 0 L →
      let d := canonical m n β t L
      clippedSum d p.τ α (field m n χ κ β t L σ) Q ≤ ee (expandedPressure m n β t σ Q + L) *
        vibrationRatio d p χ κ (Real.exp (α*β)) J σ := by
  obtain ⟨k,e,F,hk,he,_,_,hbnd⟩ := Reference.bounded hn hm hχ (by norm_num : (1:ℝ)<2)
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hrem⟩ := expanded_removal hn hm hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hq hpr hpk J hJ
  obtain ⟨η,hη,hη',hstat⟩ := expanded_static hn hm p hq (hr.trans hpr)
  obtain ⟨H,hH,hc⟩ := cost_expanded hn hm p
  let A := 2*coefficient m n 1 p.δ*Real.log 2+3+2*(J+2)+1
  have hA : 0 < A := by
    have := coefficient_pos m n 1 p.δ
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold A; positivity
  refine ⟨min e η,1/2/(A*H),lt_min he hη,(min_le_right _ _).trans hη',by positivity,?_⟩
  intro α ha ha'
  have hs : A*α*H ≤ 1/2 := by linarith only [(le_div_iff₀ (mul_pos hA hH)).mp ha']
  have htop : Tendsto (fun β : ℝ => α*β) atTop atTop := tendsto_id.const_mul_atTop ha
  obtain ⟨b₀,hb₀,h₀⟩ := Low.exists_log_le ha
  filter_upwards [htop.eventually_ge_atTop (F+J),htop.eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop b₀] with β h₁ h₂ hβ t ht L hL hL' σ hσ hg
  have hβ' := zero_lt_one.trans_le (hb₀.trans hβ)
  have ht₁ := (sub_le_sub_left (min_le_right e η) 1).trans ht.1
  have ht₀ : 0 < t := by linarith
  refine expanded_bound hn hm hβ' ht₀ ht.2 hL hχ hκ hpk hg ?_ ha hL' le_rfl h₂ hJ hH hs
    (hc ht₀) (hrem p hp hpr ht₀ ht.2) (hstat ⟨ht₁,ht.2⟩)
  have h₃ := (abs_le.mp (hbnd hκ hκ' hβ' (show t ∈ Icc (1-e) 2 from
    ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,by linarith [ht.2]⟩))).1
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith only [h₀ β hβ,h₁,h₃,hσ.2,Real.log_pos (by norm_num : (1:ℝ)<2)]

end LJ.Exp.Finite.Exact
