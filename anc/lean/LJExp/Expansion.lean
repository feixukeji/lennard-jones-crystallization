import LJExp.Sharp

/-!
# The pressure expansion of Theorem 1.8

`p(β, μ_t) = p_t + T r_t (log T + f_har(ℓ_t)) + o(T)` for every fixed `t > 1`, where
`f_har = -harmConst` is given by the lattice Hessian.

* Lower bound: canonical ensembles at density `r_t`.
* Upper bound at the potential `μ_t + T (log β + ϑ)`: the local upper bound for configurations with
  crystal boundary conditions at spacing `ℓ_t`.
* Upper bound at `μ_t`: convexity in `μ`, with the elementary bound `p(β, μ_s) ≤ p_s + T` for `s < t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Exp

open LJ LJ.Low LowStatement

/-- `f_har(ℓ) = log 2π - ½ ⟨log det D⟩`, the harmonic log integral per site. -/
noncomputable def fHar (m n ℓ : ℝ) : ℝ := -harmConst m n ℓ

/-- The last display of Theorem 1.8, at every fixed `μ > e`; `t` is the unique solution of `μ_t = μ`. -/
def PressureExpansion : Prop := ∀ m n : ℝ, 2 < n → n < m → ∀ μ : ℝ, Gen.e m n < μ → ∃ t : ℝ, 1 < t ∧ muT m n t = μ ∧
  (∀ s : ℝ, 1 < s → muT m n s = μ → s = t) ∧ ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    |pressure m n β μ - (pT m n t + 1 / β * rT m n t * (Real.log (1 / β) + fHar m n (ell m n t)))| ≤ ε * (1 / β)

lemma cI_one_le {D : Set Plane} {x : ℝ} (hx : 0 ≤ x) (hv : volume D ≤ ENNReal.ofReal x) :
    cI D (fun _ => 1) ≤ ENNReal.ofReal (Real.exp x) := by
  have h1 : ∀ k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * cT (Fin k) D (fun _ => 1) ≤ ENNReal.ofReal (x ^ k / k.factorial) := fun k => by
    have h2 : cT (Fin k) D (fun _ => 1) ≤ ENNReal.ofReal (x ^ k) := by
      unfold cT
      rw [setLIntegral_const, volume_pi_const, Fintype.card_fin, one_mul, ENNReal.ofReal_pow hx]
      exact pow_le_pow_left' hv k
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  unfold cI
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial x), Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum_div]

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

lemma pressure_le_of {β μ A B : ℝ} (hβ : 0 < β) (h : ∀ᶠ L : ℝ in atTop, lX m n β μ L ≤ β * (A * L ^ 2 + B * L)) :
    pressure m n β μ ≤ A := by
  have g1 : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h1 : Tendsto (fun L : ℝ => A + B * (1 / L)) atTop (𝓝 A) := by simpa using (g1.const_mul B).const_add A
  refine le_of_tendsto_of_tendsto (pressure_tendsto hn hm hβ μ) h1 ?_
  filter_upwards [h, eventually_gt_atTop 0] with L h2 hL
  rw [lX_eq hn hm hβ μ hL, div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- Configurations in large squares, completed by the crystal at spacing `ℓ_t`. -/
lemma square_energy {t : ℝ} (ht : 1 ≤ t) : ∃ (P : SPair m n (ell m n t)) (c₀ : ℝ), 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∃ δ : Finset Plane → ℝ,
      (∀ X : Finset Plane, (X : Set Plane) ⊆ squareBox L → ∃ Y : Set Plane, Y ∩ squareBox L = X ∧ IsCfg P c₀ Y (δ X)) ∧
      ∀ X : Finset Plane, (X : Set Plane) ⊆ squareBox L →
        muT m n t * X.card - EF m n X ≤ -δ X + (pT m n t + ε) * L ^ 2 := by
  classical
  have ht0 : 0 < t := by linarith
  have hℓ := ell_pos hn hm ht0
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ (ell_le hn hm ht)
  have hhalf := half_sum hn hm ht0 P
  have hlat := latEnergy_ell hn hm ht0
  have hg := gT_nonneg hn hm ht
  have hμ : muT m n t = eT m n t + gT m n t := rfl
  have hp0 : 0 ≤ pT m n t := mul_nonneg (rT_pos hn hm ht0).le hg
  refine ⟨P, c₀, hc₀, fun ε hε => ?_⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = √3 / 2 * ell m n t ^ 2 := ⟨_, rfl⟩
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hr1 : pT m n t * ω = gT m n t := by
    unfold pT rT; rw [← hω]; field_simp
  obtain ⟨C, hC, h1⟩ := HB_sites_ge hn hm hℓ
  obtain ⟨C₂, r, hC₂, hr, h2⟩ := bdS_le hn hℓ (ε := ε * ω / (4 * (C + 1))) (by positivity)
  obtain ⟨K, hK, h3⟩ := sites_near hℓ
  obtain ⟨K', hK', h4⟩ := bdr_near hℓ hr
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (18 * K),
    eventually_ge_atTop ((pT m n t * (18 * K) + C * C₂ * (K' * 18)) * 4 / ε)] with L hL1 hL2 hL3
  have hL : 0 < L := by linarith
  have hcpt := isCompact_squareBox L
  obtain ⟨J, hJ, hR⟩ := square_rim hL
  have hJ' : (J.card : ℝ) ≤ 18 * L := by linarith
  obtain ⟨S, hS⟩ := exists_sites_near hℓ hcpt.isBounded
  have f1 : (S.card : ℝ) * ω ≤ L ^ 2 + K * (18 * L) := by
    have g1 := h3 _ J hR hcpt S hS
    rw [volume_squareBox hL.le, ENNReal.toReal_ofReal (by positivity), ← hω] at g1
    have g2 := (abs_le.mp g1).2
    have g3 := mul_le_mul_of_nonneg_left hJ' hK
    linarith
  have f2 : ((bdr (ell m n t) r S).card : ℝ) ≤ K' * (18 * L) := (h4 _ J hR S hS).trans (mul_le_mul_of_nonneg_left hJ' hK')
  have hfr : ∀ p : Site, p ∉ S → triPoint (ell m n t) p ∉ squareBox L := fun p hp h =>
    hp ((hS p).mpr ⟨_, h, by rw [sub_self, norm_zero]; exact zero_le_one⟩)
  refine ⟨fun X => P.dB S (Subtype.val : X → Plane), fun X hX => ⟨SPair.frY (ell m n t) S (Subtype.val : X → Plane), ?_,
    hP S _ (Subtype.val_injective.sumElim (fun p q h => Subtype.ext (triPoint_injective hℓ.ne' h))
      fun i p h => hfr p.1 p.2 (h ▸ hX i.2))⟩, fun X hX => ?_⟩
  · ext z
    unfold SPair.frY
    rw [Set.Sum.elim_range]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, h2⟩
      · exact i.2
      · exact absurd h2 (hfr p.1 p.2)
    · exact fun hz => ⟨Or.inl ⟨⟨z, hz⟩, rfl⟩, hX hz⟩
  · have g1 : HB m n (ell m n t) S (Subtype.val : X → Plane) ≤ EF m n X := by
      rw [EF_HF]
      unfold HB HF
      have : ∑ i : X, ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖i.1 - triPoint (ell m n t) p.1‖ ≤ 0 :=
        Finset.sum_nonpos fun i _ => tsum_nonpos fun p => V_nonpos hn hm (by
          by_contra hlt
          push Not at hlt
          exact p.2 ((hS p.1).mpr ⟨i.1, hX i.2, by rw [norm_sub_rev]; exact hlt.le⟩))
      linarith
    have g2 := h1 S
    rw [hlat] at g2
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have g3 : C * bdS n (ell m n t) S ≤ ε / 4 * (S.card * ω) + C * C₂ * (K' * (18 * L)) := by
      have g4 := mul_le_mul_of_nonneg_left (h2 S) hC
      have g5 : C * (ε * ω / (4 * (C + 1))) ≤ ε / 4 * ω := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : 0 < ε * ω := by positivity
        nlinarith
      calc _ ≤ C * (ε * ω / (4 * (C + 1)) * S.card + C₂ * (bdr (ell m n t) r S).card) := g4
        _ = C * (ε * ω / (4 * (C + 1))) * S.card + C * C₂ * (bdr (ell m n t) r S).card := by ring
        _ ≤ ε / 4 * ω * S.card + C * C₂ * (K' * (18 * L)) := by gcongr
        _ = _ := by ring
    have g5 : gT m n t * S.card ≤ pT m n t * (L ^ 2 + K * (18 * L)) := by
      rw [← hr1, mul_assoc, mul_comm ω]
      exact mul_le_mul_of_nonneg_left f1 hp0
    have g6 : ε / 4 * (S.card * ω) ≤ ε / 4 * (L ^ 2 + K * (18 * L)) := mul_le_mul_of_nonneg_left f1 (by positivity)
    have g7 : (pT m n t * (18 * K) + C * C₂ * (K' * 18)) * L ≤ ε / 4 * L ^ 2 := by
      rw [div_le_iff₀ hε] at hL3
      nlinarith
    have g8 : ε / 4 * (K * (18 * L)) ≤ ε / 4 * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    change _ ≤ -P.dB S (Subtype.val : X → Plane) + _
    unfold SPair.dB
    rw [hhalf, Fintype.card_coe]
    have g9 : 0 < ε * L ^ 2 := by positivity
    rw [hμ] at *
    linarith

/-- The upper bound at the shifted potential. -/
lemma pressure_upper {t : ℝ} (ht : 1 ≤ t) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
    pressure m n (b ^ 60) (muT m n t + 1 / b ^ 60 * (60 * Real.log b + thL m n (ell m n t))) ≤ pT m n t + η * (1 / b ^ 60) := by
  have hℓ := ell_pos hn hm (show 0 < t by linarith)
  obtain ⟨P, c₀, hc₀, hP⟩ := square_energy hn hm ht
  obtain ⟨b₁, hb₁, h⟩ := SPair.upper_cfg P hn hm hℓ (η := η / 2) (K₀ := 0) hc₀ (half_pos hη)
  refine ⟨b₁, by linarith, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hβ : 0 < b ^ 60 := pow_pos hb0 60
  obtain ⟨Lb, hLb⟩ : ∃ L : ℝ, L = 62 * (⌈2 * b ^ 2 / ell m n t⌉₊ : ℝ) ^ 2 * Real.log b := ⟨_, rfl⟩
  have hLb0 : 0 ≤ Lb := by rw [hLb]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (⌈2 * (3 / 2 * b ^ 2 + 1) / b ^ 2⌉₊ + 2) ^ 2 := ⟨_, rfl⟩
  set θ := thL m n (ell m n t) with hθ
  set μ := muT m n t + 1 / b ^ 60 * (60 * Real.log b + θ) with hμ
  refine pressure_le_of hn hm (B := Lb * (18 * Q) / b ^ 60) hβ ?_
  filter_upwards [hP (η / 2 * (1 / b ^ 60)) (by positivity), eventually_ge_atTop 1] with L h1 hL1
  have hL : 0 < L := by linarith
  obtain ⟨δ, h2, h3⟩ := h1
  have h4 := h b hb 0 (by simp) (squareBox L) (isCompact_squareBox L).isBounded (isCompact_squareBox L).isClosed.measurableSet δ h2
  rw [volume_squareBox hL.le, ENNReal.toReal_ofReal (by positivity), max_self, mul_zero, zero_add, ← hLb] at h4
  obtain ⟨J, hJ, hR⟩ := square_rim hL
  have h7 : (bsq (squareBox L) (b ^ 2) : ℝ) ≤ 18 * L * Q := by
    have g1 : (bsq (squareBox L) (b ^ 2) : ℝ) ≤ J.card * Q := by rw [hQ]; exact_mod_cast bsq_rim (pow_pos hb0 2) _ J hR
    exact g1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  set A := b ^ 60 * ((pT m n t + η / 2 * (1 / b ^ 60)) * L ^ 2) with hA
  have hlog : b ^ 60 = Real.exp (60 * Real.log b) := by
    rw [show 60 * Real.log b = ((60 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul, Real.exp_log hb0]
  have h5 : cI (squareBox L) (gW m n (b ^ 60) μ) ≤ ENNReal.ofReal (Real.exp A) *
      cI (squareBox L) (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (θ + 0)) ^ X.card) * ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) := by
    rw [← cI_const_mul ENNReal.ofReal_ne_top]
    refine cI_mono (isCompact_squareBox L).isClosed.measurableSet fun X hX => ?_
    unfold gW
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : (b ^ 60 * Real.exp (θ + 0)) ^ X.card = Real.exp (X.card * (60 * Real.log b + θ)) := by
      conv_lhs => rw [hlog, add_zero, ← Real.exp_add, ← Real.exp_nat_mul]
    rw [e2, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h6 := mul_le_mul_of_nonneg_left (h3 X hX) hβ.le
    have e3 : b ^ 60 * (μ * X.card - EF m n X) = b ^ 60 * (muT m n t * X.card - EF m n X) + X.card * (60 * Real.log b + θ) := by
      rw [hμ]; field_simp; ring
    rw [e3, hA]
    linarith
  have h6 : cI (squareBox L) (gW m n (b ^ 60) μ) ≤ ENNReal.ofReal (Real.exp (A + (L ^ 2 * (η / 2) + Lb * (18 * L * Q)))) := by
    refine h5.trans ((mul_le_mul_right h4 _).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left h7 hLb0
    linarith
  have h8 : lX m n (b ^ 60) μ L ≤ A + (L ^ 2 * (η / 2) + Lb * (18 * L * Q)) := by
    refine (Real.log_le_iff_le_exp (by linarith [one_le_sqX hn hm hβ μ L])).mpr ?_
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h6
  refine h8.trans (le_of_eq ?_)
  rw [hA]
  field_simp
  ring

/-- The elementary bound. -/
lemma pressure_trivial {t β : ℝ} (ht : 1 ≤ t) (hβ : 0 < β) : pressure m n β (muT m n t) ≤ pT m n t + 1 / β := by
  obtain ⟨P, c₀, hc₀, hP⟩ := square_energy hn hm ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine pressure_le_of hn hm (B := 0) hβ ?_
  filter_upwards [hP ε hε, eventually_ge_atTop 1] with L h1 hL1
  have hL : 0 < L := by linarith
  obtain ⟨δ, h2, h3⟩ := h1
  set A := β * ((pT m n t + ε) * L ^ 2) with hA
  have h5 : cI (squareBox L) (gW m n β (muT m n t)) ≤ ENNReal.ofReal (Real.exp A) * cI (squareBox L) (fun _ => 1) := by
    rw [← cI_const_mul ENNReal.ofReal_ne_top]
    refine cI_mono (isCompact_squareBox L).isClosed.measurableSet fun X hX => ?_
    rw [mul_one]
    unfold gW
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    obtain ⟨Y, -, hY⟩ := h2 X hX
    have h6 := hY.nonneg
    rw [hA]
    exact mul_le_mul_of_nonneg_left (by linarith [h3 X hX]) hβ.le
  have h6 : cI (squareBox L) (gW m n β (muT m n t)) ≤ ENNReal.ofReal (Real.exp (A + L ^ 2)) := by
    refine h5.trans ((mul_le_mul_right (cI_one_le (x := L ^ 2) (by positivity) (volume_squareBox hL.le).le) _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h8 : lX m n β (muT m n t) L ≤ A + L ^ 2 := by
    refine (Real.log_le_iff_le_exp (by linarith [one_le_sqX hn hm hβ (muT m n t) L])).mpr ?_
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h6
  refine h8.trans (le_of_eq ?_)
  rw [hA]
  field_simp
  ring

/-- The lower bound. -/
lemma pressure_lower {t : ℝ} (ht : 1 ≤ t) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ μ : ℝ,
    rT m n t * (b ^ 60 * (μ - eT m n t) - (60 * Real.log b + thL m n (ell m n t)) - η) / b ^ 60 ≤ pressure m n (b ^ 60) μ := by
  have ht0 : 0 < t := by linarith
  have hℓ := ell_pos hn hm ht0
  obtain ⟨P, -⟩ := exists_good hn hm hℓ (ell_le hn hm ht)
  have hρ := rT_pos hn hm ht0
  have hρℓ : √3 / 2 * ell m n t ^ 2 ≤ 1 / rT m n t := by unfold rT; rw [one_div, inv_inv]
  have hlat := latEnergy_ell hn hm ht0
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = rT m n t := ⟨_, rfl⟩
  rw [← hρe] at hρ hρℓ ⊢
  obtain ⟨b₁, hb₁, h⟩ := le_hard_LZ hn hm hℓ P hρ (show 0 < 4 / √ρ by positivity) hρℓ hη
  refine ⟨b₁, hb₁, fun b hb μ => ?_⟩
  have hb0 : 0 < b := by linarith
  have hβ : 0 < b ^ 60 := pow_pos hb0 60
  have hside : Tendsto (fun N : ℕ => √((N : ℝ) / ρ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hρ)
  refine ge_of_tendsto ((pressure_tendsto hn hm hβ μ).comp hside) ?_
  filter_upwards [h b hb, eventually_ge_atTop 1] with N h1 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < √((N : ℝ) / ρ) := Real.sqrt_pos.mpr (by positivity)
  have h2 := h1 _ (hardBox_square hρ hN)
  set D := squareBox √((N : ℝ) / ρ) with hD
  have hE := fun N => sq_ens hn hm hL N 0
  have hZ := (hE N).partition_pos hβ.le
  have h3 : Real.exp (b ^ 60 * μ * N) * partition (b ^ 60) D (N := N) (Gen.energy m n) ≤ grandPartition m n (b ^ 60) μ D :=
    (grand_eq hn hm hβ μ hE).1.le_tsum N fun j _ => mul_nonneg (Real.exp_pos _).le ((hE j).partition_pos hβ.le).le
  have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) h3
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h4
  unfold LZ at h2
  rw [hlat] at h2
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by positivity)]
  have h6 : N * (b ^ 60 * (μ - eT m n t) - (60 * Real.log b + thL m n (ell m n t)) - η) ≤ Real.log (grandPartition m n (b ^ 60) μ D) :=
    by linarith
  rw [div_le_div_iff₀ hβ (by positivity)]
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ b ^ 60 by positivity)
  calc ρ * (b ^ 60 * (μ - eT m n t) - (60 * Real.log b + thL m n (ell m n t)) - η) * (b ^ 60 * (N / ρ)) =
      b ^ 60 * (N * (b ^ 60 * (μ - eT m n t) - (60 * Real.log b + thL m n (ell m n t)) - η)) := by field_simp
    _ ≤ _ := h7
    _ = _ := mul_comm _ _

/-- The expansion at `μ_t`. -/
theorem expansion {t : ℝ} (ht : 1 < t) {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    |pressure m n β (muT m n t) - (pT m n t - 1 / β * rT m n t * (Real.log β + thL m n (ell m n t)))| ≤ ε * (1 / β) := by
  have ht0 : 0 < t := by linarith
  have hr0 := rT_pos hn hm ht0
  have hr1 := rT_pos hn hm one_pos
  obtain ⟨c, hc⟩ : ∃ c, c = |Gen.e m n| * (m / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos (abs_e hn hm).2 (by linarith)
  obtain ⟨b₁, hb₁, hU⟩ := pressure_upper hn hm ht.le (half_pos hε)
  obtain ⟨b₂, hb₂, hL⟩ := pressure_lower hn hm ht.le (η := ε / rT m n t) (by positivity)
  set θ := thL m n (ell m n t) with hθ
  -- the small quantities
  have k1 : Tendsto (fun y : ℝ => Real.log y ^ 1 / (1 * y + 0)) atTop (𝓝 0) := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have k2 : Tendsto (fun y : ℝ => Real.log y ^ 2 / (1 * y + 0)) atTop (𝓝 0) := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have k0 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have j1 : Tendsto (fun y : ℝ => (2 * Real.log y + θ) * (1 / y)) atTop (𝓝 0) := by
    have h1 := (k1.const_mul 2).add (k0.const_mul θ)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun y => ?_
    ring
  have j2 : Tendsto (fun y : ℝ => (2 * Real.log y + θ) ^ 2 * (1 / y)) atTop (𝓝 0) := by
    have h1 := ((k2.const_mul 4).add (k1.const_mul (4 * θ))).add (k0.const_mul (θ ^ 2))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun y => ?_
    ring
  have hsq := Real.tendsto_sqrt_atTop
  have ev : ∀ᶠ β : ℝ in atTop, 1 ≤ Real.log β + θ ∧ (2 * Real.log √β + θ) * (1 / √β) * rT m n 1 < ε / 4 ∧
      (2 * Real.log √β + θ) * (1 / √β) + rT m n t * ((2 * Real.log √β + θ) ^ 2 * (1 / √β)) < ε / 4 * c ∧ 1 / √β < t - 1 := by
    refine (((tendsto_atTop_add_const_right _ θ Real.tendsto_log_atTop).eventually_ge_atTop 1).and ?_)
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · have := (j1.comp hsq).mul_const (rT m n 1)
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    · have := (j1.comp hsq).add ((j2.comp hsq).const_mul (rT m n t))
      rw [mul_zero, add_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    · exact (k0.comp hsq).eventually (gt_mem_nhds (by linarith))
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp ev
  have hmax : 1 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
  refine ⟨max (max b₁ b₂ ^ 60) β₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun β hβ => ?_⟩
  obtain ⟨hl1, e1, e2, e3⟩ := hβ₁ β ((le_max_right _ _).trans hβ)
  obtain ⟨b, hb, hbβ, hlog⟩ := exists_b60 hmax ((le_max_left _ _).trans hβ)
  have hb0 : 0 < b := by linarith
  have hβ0 : 0 < β := by rw [← hbβ]; positivity
  have hU' := hU b ((le_max_left _ _).trans hb)
  have hL' := hL b ((le_max_right _ _).trans hb) (muT m n t)
  rw [hbβ, hlog] at hU' hL'
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hl2 : 2 * Real.log √β = Real.log β := by rw [Real.log_sqrt hβ0.le]; ring
  rw [hl2] at e1 e2
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / √β := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hT : 1 / β = κ ^ 2 := by rw [hκ, div_pow, one_pow, Real.sq_sqrt hβ0.le]
  obtain ⟨T, hTd⟩ : ∃ T, T = 1 / β := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTd]; positivity
  obtain ⟨lam, hlam⟩ : ∃ l, l = Real.log β + θ := ⟨_, rfl⟩
  rw [← hκ, ← hlam] at e1 e2
  rw [← hκ] at e3
  rw [← hlam] at hl1 hU' hL' ⊢
  rw [← hTd] at hU' hT ⊢
  have hpd : pT m n t = rT m n t * gT m n t := rfl
  have hmd : muT m n t = eT m n t + gT m n t := rfl
  rw [abs_le]
  constructor
  · have h1 : rT m n t * (β * (muT m n t - eT m n t) - lam - ε / rT m n t) / β = pT m n t - T * rT m n t * lam - ε * T := by
      rw [hTd, hpd, hmd]; field_simp; ring
    rw [h1] at hL'
    linarith
  · -- the point `s = t - κ`
    set s := t - κ with hs
    have hs1 : 1 ≤ s := by linarith
    have hst : s ≤ t := by linarith
    obtain ⟨h, hh⟩ : ∃ h, h = muT m n t - muT m n s := ⟨_, rfl⟩
    have h1 : c * κ ≤ h := by
      have := muT_rate hn hm hs1 hst
      rw [← hc, ← hh, show t - s = κ by rw [hs]; ring] at this
      exact this
    have hh0 : 0 < h := lt_of_lt_of_le (by positivity) h1
    have h2 : rT m n t - rT m n s ≤ rT m n 1 * κ := by
      have := rT_rate hn hm hs1 hst
      rwa [show t - s = κ by rw [hs]; ring] at this
    have h3 : pT m n s ≤ pT m n t - rT m n s * h := by
      have := pT_max hn hm hs1 hst
      have e : pT m n s = rT m n s * (muT m n t - eT m n s) - rT m n s * h := by
        rw [hh]; unfold pT muT; ring
      linarith
    have h4 := pressure_trivial hn hm hs1 hβ0
    rw [← hTd] at h4
    set d := T * lam with hd
    have hd0 : 0 < d := by rw [hd]; positivity
    have h5 := (pressure_convex hn hm hβ0).2 (mem_univ (muT m n s)) (mem_univ (muT m n t + d))
      (show 0 ≤ d / (h + d) by positivity) (show 0 ≤ h / (h + d) by positivity) (by field_simp; ring)
    simp only [smul_eq_mul] at h5
    have h6 : d / (h + d) * muT m n s + h / (h + d) * (muT m n t + d) = muT m n t := by
      have : muT m n s = muT m n t - h := by rw [hh]; ring
      rw [this]; field_simp; ring
    rw [h6] at h5
    have h7 : (h + d) * pressure m n β (muT m n t) ≤ d * pressure m n β (muT m n s) + h * pressure m n β (muT m n t + d) := by
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ h + d by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    have h8 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add h3 le_rfl)) hd0.le
    have h9 := mul_le_mul_of_nonneg_left hU' hh0.le
    -- the error terms
    have h10 : d * h * (rT m n t - rT m n s) ≤ ε / 4 * (h * T) := by
      have g1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d * h by positivity)
      have g2 := mul_le_mul_of_nonneg_left e1.le (show 0 ≤ h * T by positivity)
      calc _ ≤ d * h * (rT m n 1 * κ) := g1
        _ = h * T * (lam * κ * rT m n 1) := by rw [hd]; ring
        _ ≤ _ := g2
        _ = _ := by ring
    have h11 : d * T + rT m n t * d ^ 2 ≤ ε / 4 * (h * T) := by
      have g0 : d * T + rT m n t * d ^ 2 = κ * T * (lam * κ + rT m n t * (lam ^ 2 * κ)) := by
        have e5 : κ * T * (lam * κ + rT m n t * (lam ^ 2 * κ)) = κ ^ 2 * (T * (lam + rT m n t * lam ^ 2)) := by ring
        rw [e5, ← hT, hd]; ring
      have g1 := mul_le_mul_of_nonneg_left e2.le (show 0 ≤ κ * T by positivity)
      have g2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 4 * T by positivity)
      calc _ = κ * T * (lam * κ + rT m n t * (lam ^ 2 * κ)) := g0
        _ ≤ κ * T * (ε / 4 * c) := g1
        _ = ε / 4 * T * (c * κ) := by ring
        _ ≤ _ := g2
        _ = _ := by ring
    have h12 : (h + d) * (pressure m n β (muT m n t) - (pT m n t - T * rT m n t * lam)) ≤ (h + d) * (ε * T) := by
      have : 0 < d * (ε * T) := by positivity
      have e4 : T * rT m n t * lam = rT m n t * d := by rw [hd]; ring
      rw [e4]
      clear hU hL k1 k2 k0 j1 j2 ev hβ₁ h5 h6 e1 e2 hL' hU'
      generalize pressure m n β (muT m n t) = p0 at *
      generalize pressure m n β (muT m n s) = p1 at *
      generalize pressure m n β (muT m n t + d) = p2 at *
      linarith
    exact le_of_mul_le_mul_left h12 (by positivity)

end

/-- **Theorem 1.8**, the expansion of the pressure. -/
theorem pressureExpansion : PressureExpansion := fun m n hn hm μ hμ => by
  obtain ⟨t, ⟨ht, h1⟩, h2⟩ := exists_unique_t hn hm hμ
  refine ⟨t, ht, h1, fun s hs h3 => h2 s ⟨hs, h3⟩, fun ε hε => ?_⟩
  obtain ⟨β₀, hβ₀, h⟩ := expansion hn hm ht hε
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  have h4 := h β hβ
  have e : harmConst m n (ell m n t) = thL m n (ell m n t) := by
    rw [harmConst_eq hn hm (ell_pos hn hm (by linarith))]; unfold thL; ring
  rw [h1] at h4
  unfold fHar
  rw [e, one_div, Real.log_inv, ← one_div]
  refine le_of_eq_of_le ?_ h4
  congr 1
  ring

end LJ.Exp
