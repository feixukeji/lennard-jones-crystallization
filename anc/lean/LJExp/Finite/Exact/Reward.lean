import LJExp.Finite.Exact.Hull

/-!
# Upper side of the comparison on a free square

All particle counts are included. `vibrationRatio` is the remaining
centred-integral factor. The reference field includes a `2/L` decrement
so that the sum over particle numbers contributes at most `L` in the log.
-/

open MeasureTheory Filter Set
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {χ : ℝ → ℝ}
  {m n β t tp κ σ J B α L H U : ℝ}

def weight (d : Box) (τ α : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  ee (-d.β * Gen.energy d.m d.n x + α*d.β * failures d.ℓ τ x)

lemma class_integral (hb : 0 < d.β) (ha : 0 < α) (f : c.Facts d p)
    (hl : Real.log (c.Z d p) + α*d.β*c.k + price c.w.val + 3*α*d.β*c.k ≤ U) :
    (∫⁻ z in c.sites d p, weight d p.τ α (c.X z)) ≤ ee (bill U (3*α*d.β) c) := by
  let C := bill U (3*α*d.β) c - Real.log (c.Z d p)
  have h₁ (z) (hz : z ∈ c.sites d p) : weight d p.τ α (c.X z) ≤
      ee C * ENNReal.ofReal (c.g d z) := by
    rw [weight,Fiber.g,ee,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold C bill
    linarith only [hl,mul_le_mul_of_nonneg_left (failures_le hz) (mul_pos ha hb).le]
  refine (setLIntegral_mono' f.law.measurable h₁).trans_eq ?_
  rw [lintegral_const_mul' _ _ (show ee C ≠ ⊤ from ENNReal.ofReal_ne_top),← f.law.partition]
  have hz : 0 < c.Z d p := f.law.pos
  change ee C * ENNReal.ofReal (c.Z d p) = _
  rw [ee,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold C
  rw [Real.exp_sub,Real.exp_log hz,div_mul_cancel₀ _ hz.ne']
  rfl

def field (m n : ℝ) (χ : ℝ → ℝ) (κ β t L σ : ℝ) :=
  β*gT m n t + σ - Comparison.siteFree m n χ κ β t - 2/L

def pressureTerm (m n β t L σ : ℝ) :=
  (β*gT m n t + σ) * (rT m n t * (L+Comparison.collar m n)^2)

def clippedSum (d : Box) (τ α μ : ℝ) (Q : Set Plane) :=
  ∑' N : ℕ, ee (μ*N) * rewarded d.β α Q (N := N)
    (Gen.energy d.m d.n) (failures d.ℓ τ)

def squareSum (d : Box) (τ α μ : ℝ) := clippedSum d τ α μ (Local.square 0 d.L)

def clippedPressure (m n β t L σ : ℝ) (Q : Set Plane) :=
  β*gT m n t * (rT m n t * (L+Comparison.collar m n)^2) +
    σ * (rT m n t * (volume Q).toReal)

lemma convex_square (z : Plane) (L : ℝ) : Convex ℝ (Local.square z L) := by
  intro x hx y hy a b ha hb hab i
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply]
  exact convex_Ico _ _ (hx i) (hy i) ha hb hab

lemma pressure_full (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hL : 0 ≤ L) (hσ : 0 ≤ σ) :
    clippedPressure m n β t L σ (Local.square 0 L) ≤ pressureTerm m n β t L σ := by
  unfold clippedPressure pressureTerm
  rw [Local.volume_square _ hL,ENNReal.toReal_ofReal (sq_nonneg _),add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Comparison.area_lower hL _ _) (rT_pos hn hm ht).le) hσ)

lemma square_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β) (ht : t ∈ Ioo 1 tp) (hL : 1 ≤ L)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hσ : 0 ≤ σ) (hf : Real.log β - fBeta m n χ κ β (ell m n t) + σ ≤ 2*Real.log (2*B))
    (ha : 0 < α) (hLB : L ≤ B) (hB : B ≤ Real.exp (α*β)) (hlog : Real.log 2 ≤ α*β)
    (hJ : 0 < J) (hH : 0 < H)
    (hsmall : (2*coefficient m n tp p.δ*Real.log 2+3+2*(J+2)+1)*α*H ≤ 1/2)
    (hcost : ∀ {N : ℕ} {c : Fiber N}, c.Facts (canonical m n β t L) p →
      Comparison.strainCost c (canonical m n β t L) p + c.k ≤
        H * Comparison.cost m n t L (c.Y (canonical m n β t L) p))
    (hrem : ∀ {N : ℕ} {c : Fiber N}, c.Facts (canonical m n β t L) p →
      c.Budget (canonical m n β t L) p) :
    ∀ Q : Set Plane, Convex ℝ Q → MeasurableSet Q → Q ⊆ Local.square 0 L →
    let d := canonical m n β t L
    clippedSum d p.τ α (field m n χ κ β t L σ) Q ≤
      ee (clippedPressure m n β t L σ Q + L) * vibrationRatio d p χ κ B J σ := by
  intro Q hQ hQm hsub d
  let R := vibrationRatio d p χ κ B J σ
  let μ := field m n χ κ β t L σ
  let P := clippedPressure m n β t L σ Q
  by_cases htop : R = ⊤
  · change _ ≤ ee (P + L) * R
    rw [htop, ENNReal.mul_top (show ee (P+L) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
    exact le_top
  have hR : 0 < R.toReal := ENNReal.toReal_pos
    (one_pos.trans_le (show 1 ≤ R from le_max_left _ _)).ne' htop
  let D := Real.log R.toReal
  have h := canonical_regime hn hm hb ht.1 hL
  have hL₀ := zero_lt_one.trans_le hL
  have hcube : L^3 ≤ Real.exp (3*α*β) := by
    refine (pow_le_pow_left₀ hL₀.le (hLB.trans hB) 3).trans_eq ?_
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hv : volume Q ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [Local.volume_square _ hL₀.le]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have hterm (N : ℕ) : ee (μ*N) * rewarded β α Q (N := N)
      (Gen.energy m n) (failures (ell m n t) p.τ) ≤
      ENNReal.ofReal (Real.exp (P+D) * Real.exp (-(1/L))^N) := by
    let T := LowStatement.confs Q N
    let F := T.indicator (weight d p.τ α)
    have hperm (e : Equiv.Perm (Fin N)) (x) : F (Comparison.reorder e x) = F x := by
      have he : Comparison.reorder e x ∈ T ↔ x ∈ T :=
        ⟨fun h i => by simpa [Comparison.reorder] using h (e.symm i),fun h i => h (e i)⟩
      simp only [F,indicator,he,weight,failures_perm]
      rw [Comparison.energy_perm h.hn h.hm]
    have hslices : Comparison.Slices F L (3*α*β) (P+D-μ*N-2*N/L) := by
      refine slices_on (d := d) h p (fun _ _ _ _ => Or.inl rfl) fun c hv => ?_
      let f := c.facts h hv
      by_cases hex : ∃ z ∈ c.sites d p, c.X z ∈ T
      · obtain ⟨z,hz,hx⟩ := hex
        refine le_trans (lintegral_mono fun z => indicator_le_self T _ (c.X z)) (class_integral h.hb ha f ?_)
        have h₁ := fiber_log hn hm hb ht hL hχ hk hr hf ha hLB hB hlog hJ hH hsmall
          f (hcost f) (hrem f) htop z hz
        have h₂ := mul_le_mul_of_nonneg_left (clipped_area h.spacing f hz hQ hQm ‹volume Q ≠ ⊤› hx) hσ
        unfold P clippedPressure μ field
        unfold bulk at h₁
        change σ * _ ≤ σ * (rT m n t * _) at h₂
        rw [show d.β = β from rfl]
        unfold D R d
        linarith only [h₁,h₂,show 2/L*N = 2*N/L by ring]
      · push Not at hex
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

/-- Uniform for every real side between one and the exponential cap.
The second tolerance may be specified before choosing the deletion radius.
The only factor still to be controlled is the centred vibration ratio. -/
theorem clipped_reward (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Ioo 1 tp, ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) →
    ∀ σ ∈ Icc 0 J, ∀ Q : Set Plane, Convex ℝ Q → MeasurableSet Q → Q ⊆ Local.square 0 L →
      let d := canonical m n β t L
      clippedSum d p.τ α (field m n χ κ β t L σ) Q ≤ ee (clippedPressure m n β t L σ Q + L) *
        vibrationRatio d p χ κ (Real.exp (α*β)) J σ := by
  obtain ⟨k,η,F,hk,he,-,_,hbnd⟩ := Reference.bounded hn hm hχ htp
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hrem⟩ := Comparison.trim_control hn hm htp hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpk J hJ
  obtain ⟨H,hH,hc⟩ := charge_all hn hm p
  let A := 2*coefficient m n tp p.δ*Real.log 2+3+2*(J+2)+1
  have hA : 0 < A := by
    have := coefficient_pos m n tp p.δ
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold A; positivity
  refine ⟨1/2/(A*H),by positivity,?_⟩
  intro α ha ha'
  have hs : A*α*H ≤ 1/2 := by
    linarith only [(le_div_iff₀ (mul_pos hA hH)).mp ha']
  have htop : Tendsto (fun β : ℝ => α*β) atTop atTop := tendsto_id.const_mul_atTop ha
  obtain ⟨b₀,hb₀,h₀⟩ := Low.exists_log_le ha
  filter_upwards [htop.eventually_ge_atTop (F+J),htop.eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop b₀] with β h₁ h₂ hβ t ht L hL hL' σ hσ
  have hβ' := zero_lt_one.trans_le (hb₀.trans hβ)
  refine square_bound hn hm hβ' ht hL hχ hκ hpk hσ.1 ?_ ha hL' le_rfl h₂ hJ hH hs
    (hc ht.1 hL) (hrem p hp hpr ht hL)
  have h₃ := (abs_le.mp (hbnd hκ hκ' hβ'
    (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2.le⟩))).1
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith only [h₀ β hβ,h₁,h₃,hσ.2,Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem square_reward (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b : ℝ, 0 < b → b ≤ 1/50 → ∃ r : ℝ, 10 ≤ r ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Ioo 1 tp, ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) →
    ∀ σ ∈ Icc 0 J,
      let d := canonical m n β t L
      squareSum d p.τ α (field m n χ κ β t L σ) ≤ ee (pressureTerm m n β t L σ + L) *
        vibrationRatio d p χ κ (Real.exp (α*β)) J σ := by
  obtain ⟨k,hk,h⟩ := clipped_reward hn hm hχ htp
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨r,hr,hh⟩ := h κ hκ hκ' b hb hb'
  refine ⟨r,hr,?_⟩
  intro p hp hpr hpk J hJ
  obtain ⟨a,ha,hh'⟩ := hh p hp hpr hpk J hJ
  refine ⟨a,ha,?_⟩
  intro α hα hα'
  filter_upwards [hh' α hα hα'] with β hβ t ht L hL hL' σ hσ
  exact (hβ t ht L hL hL' σ hσ _ (convex_square _ _) (Local.measurableSet_square _ _) Subset.rfl).trans
    (mul_le_mul_left (ee_mono (add_le_add (pressure_full hn hm (zero_lt_one.trans ht.1)
      (zero_le_one.trans hL) hσ.1) le_rfl)) _)

end LJ.Exp.Finite.Exact
