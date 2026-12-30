import LJExp.Finite.Exact.Hard
import LJExp.Finite.Exact.Reward

/-!
# Comparing a hard-wall trial and the rewarded square

The test spacing may approach the optimal spacing from the compressed
side. The estimate has an explicit area surplus and the ratio defined in
`Residual`; the two extensive terms involving `siteFree` cancel exactly.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)
open LowStatement (partition confs)

variable {N : ℕ} {m n k R ε β t tp δ K κ τ α ρ L σ : ℝ} {χ : ℝ → ℝ} {Λ : Set Plane}

/-- A fixed tolerance works for all comparison spacings sufficiently
close to the ground-state spacing. -/
theorem transfer_test (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ K δ : ℝ, 0 < τ ∧ 0 < K ∧ 0 < δ ∧
    ∀ t : ℝ, 1 < t → t ≤ 1+δ → ∀ s : ℝ, s ≤ τ →
    ∀ {N : ℕ} (x : Fin N → Plane), (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) ≤
      K * failures (ell m n t) s x := by
  let a := Gen.spacing m n
  let d := min ε (a/4)
  have ha : 0 < a := Gen.spacing_pos hn hm
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨τ,K,hτ,_,hK,h⟩ := propagate_hard ha (by positivity : 0 < 2*R) (by positivity : 0 < d/4)
  refine ⟨τ,K,d/2/(2*R+a),hτ,hK,by positivity,?_⟩
  intro t ht ht' s hs N x
  let ℓ := ell m n t
  have hl : 0 < ℓ := ell_pos hn hm (zero_lt_one.trans ht)
  have hc : |ℓ/a-1| * (2*R+a) ≤ d/2 := by
    have hr := rT_pos hn hm one_pos
    have h₁ := Reference.ratio_close hn hm one_pos ht
    rw [show ell m n 1 = a by simp [ell,a], abs_sub_comm (rT m n 1),
      abs_of_nonneg (sub_nonneg.mpr (Reference.rho_mono hn hm one_pos ht.le))] at h₁
    have h₂ := h₁.trans (rT_rate hn hm le_rfl ht.le)
    rw [mul_comm (rT m n 1)] at h₂
    rw [← le_div_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_right h₂ hr).trans (by linarith)
  let y := (a/ℓ) • x
  have h₁ (i) (hx : Gen.Regular a (2*R) (d/4) y i) : Gen.Regular a R ε x i := by
    have h₂ := Reference.regular_scale ha hR hd (min_le_right _ _) (min_le_left _ _)
      (div_pos hl ha) hc hx
    have he : ℓ/a * (a/ℓ) = 1 := by field_simp
    rwa [show y = _ from rfl, smul_smul, he, one_smul] at h₂
  have h₂ : Gen.nDefective a R ε x ≤ Gen.nDefective a (2*R) (d/4) y :=
    Nat.card_le_card_of_injective
      (fun i : {i // ¬ Gen.Regular a R ε x i} =>
        (⟨i.1,mt (h₁ i.1) i.2⟩ : {i // ¬ Gen.Regular a (2*R) (d/4) y i}))
      (fun _ _ he => Subtype.ext (congrArg (fun z : {i // ¬ Gen.Regular a (2*R) (d/4) y i} => z.val) he))
  refine ((Nat.cast_le.mpr h₂).trans (h y)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  have he : Gen.resc a y = Gen.resc ℓ x := Comparison.resc_twice ha hl x
  rw [he]
  let z := Gen.resc ℓ x
  have h₃ : Labels.failures τ z ≤ Labels.failures s z := by
    let g := fun i : {i // ¬Local.Hexagonal τ z i} =>
      (⟨i.val, fun ⟨ν,hν⟩ => i.2 ⟨ν,Labels.relax hν hs⟩⟩ : {i // ¬Local.Hexagonal s z i})
    exact Nat.card_le_card_of_injective g (fun _ _ e =>
      Subtype.ext (congrArg (fun i : {i // ¬Local.Hexagonal s z i} => i.val) e))
  exact Nat.cast_le.mpr h₃

def hardFraction (m n R ε : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) / N

private lemma reward_mean (hn : 2 < n) (hm : n < m) (hρ : 0 < ρ) (hN : 1 ≤ N)
    (hΛ : Local.HardBox ρ k N Λ) (hb : 0 < β) (ha : 0 < α) (hK : 0 < K)
    (htr : ∀ x : Fin N → Plane, (Gen.nDefective (Gen.spacing m n) R ε x : ℝ) ≤
      K * failures (ell m n t) τ x) :
    ee (Real.log (partition β Λ (N := N) (Gen.energy m n)) + α*β/K*N *
      canonMean β Λ (N := N) (Gen.energy m n) (hardFraction m n R ε)) ≤
      rewarded β α Λ (N := N) (Gen.energy m n) (failures (ell m n t) τ) := by
  let H := failures (ell m n t) τ (N := N)
  let U := Gen.energy m n (N := N)
  let F := hardFraction m n R ε (N := N)
  let W := fun x => Real.exp (-β * U x)
  let μ := (volume : Measure (Fin N → Plane)).restrict (confs Λ N)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := Low.hard_ens hn hm hρ hN hΛ 0
  have hp : 0 < ∫ x, W x ∂μ := h.integral_pos hb.le
  have hmH : Measurable H := measurable_hexCount τ (fun x => Gen.resc (ell m n t) x)
    (fun _ => by unfold Gen.resc; fun_prop) id
  have hH : ∀ x, 0 ≤ H x ∧ H x ≤ N := fun _ => ⟨hexCount_nonneg _ _ _,hexCount_le _ _ _⟩
  have hi : Integrable (fun x => H x * W x) μ := by
    refine ((h.integrable_exp hb.le).const_mul (N:ℝ)).mono'
      (hmH.aestronglyMeasurable.mul (h.integrable_exp hb.le).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hH x).1 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hH x).2 (Real.exp_pos _).le
  have h₁ : (∫ x, (N:ℝ) * (F x * W x) ∂μ) ≤ (∫ x, K * (H x * W x) ∂μ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hi.const_mul _) (ae_of_all _ fun x => ?_)
    · unfold F W hardFraction; positivity
    · dsimp only
      rw [← mul_assoc,mul_comm (N:ℝ),show F x * N = _ from div_mul_cancel₀ _ hN'.ne',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (htr x) (Real.exp_pos _).le
  rw [integral_const_mul,integral_const_mul] at h₁
  have h₂ : (N:ℝ) * canonMean β Λ U F ≤ K * canonMean β Λ U H := by
    change (N:ℝ) * ((∫ x, F x * W x ∂μ) / ∫ x, W x ∂μ) ≤
      K * ((∫ x, H x * W x ∂μ) / ∫ x, W x ∂μ)
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ hp.le
  refine le_trans (ee_mono (add_le_add le_rfl ?_)) (reward_jensen hb.le ha.le hmH hH
    (h.partition_pos hb.le))
  exact (le_of_eq (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ α*β/K by positivity)).trans_eq (by field_simp; rfl))

def surplus (m n β t L σ : ℝ) (N : ℕ) :=
  (β*gT m n t+σ)*(rT m n t*(L+Comparison.collar m n)^2-N) + L + 2*N/L

/-- The field is chosen by the spacing. The particle number in the domain
is arbitrary; there is no matching premise on its area. -/
theorem compare_square (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (htp : 1 < tp) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ κ₀ τ K δ : ℝ, 0 < κ₀ ∧ 0 < τ ∧ 0 < K ∧ 0 < δ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ b : ℝ, 0 < b → b ≤ 1/50 →
    ∃ r C : ℝ, 10 ≤ r ∧ 0 < C ∧
    ∀ p : Geometry, p.τ₀ = b → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ β : ℝ in atTop, ∀ t ∈ Ioo 1 tp, t ≤ 1+δ →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
    ∀ L : ℝ, 1 ≤ L → L ≤ Real.exp (α*β) → Λ ⊆ Local.square 0 L →
    ∀ σ ∈ Icc 0 J, ee (α*β/K*N * canonMean β Λ (N := N) (Gen.energy m n)
      (hardFraction m n R ε)) ≤
        ee (C*β*N*bn n u + surplus m n β t L σ N) *
          vibrationRatio (canonical m n β t L) p χ κ (Real.exp (α*β)) J σ := by
  obtain ⟨τ,K,δ,hτ,hK,hδ,htr⟩ := transfer_test hn hm hR hε
  obtain ⟨k₁,η,hk₁,he,-,hd⟩ := hard_trial_lower hn hm hχ htp hk
  obtain ⟨k₂,hk₂,hu⟩ := square_reward hn hm hχ htp
  refine ⟨min k₁ k₂,τ,K,δ,lt_min hk₁ hk₂,hτ,hK,hδ,?_⟩
  intro κ hκ hκ' b hb hb'
  obtain ⟨a,C,b₀,ha,hC,hb₀,htrial⟩ := hd κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨r,hr,hupper⟩ := hu κ hκ (hκ'.trans (min_le_right _ _)) b hb hb'
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp hpr hpτ hpk J hJ
  obtain ⟨α₀,hα₀,h₀⟩ := hupper p hp hpr hpk J hJ
  refine ⟨min a α₀,lt_min ha hα₀,?_⟩
  intro α hα hα'
  filter_upwards [h₀ α hα (hα'.trans (min_le_right _ _)), eventually_ge_atTop b₀]
    with β hu' hβ t ht ht' ρ hρ hρ' N hN Λ hΛ u hu₁ hu₂ hu₃ L hL hL' hΛ' σ hσ
  have hb₁ := zero_lt_one.trans_le (hb₀.trans hβ)
  have hc : u ≤ cap a β := hu₂.trans (Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (hα'.trans (min_le_left _ _)) hb₁.le))))
  have h₁ := htrial β hβ t ⟨by linarith [ht.1],ht.2.le⟩ ρ hρ hρ'
    (hρ'.trans (Reference.rho_mono hn hm one_pos ht.1.le)) N hN Λ hΛ u hu₁ hc hu₃
  have h₂ := Real.log_le_log (Real.exp_pos _) h₁
  rw [Real.log_exp] at h₂
  have h₃ := reward_mean hn hm hρ hN hΛ hb₁ hα hK (htr t ht.1 ht' p.τ hpτ)
  let d := canonical m n β t L
  let μ := field m n χ κ β t L σ
  let P := pressureTerm m n β t L σ
  let U := Gen.energy m n (N := N)
  let F := hardFraction m n R ε (N := N)
  let Y := α*β/K*N * canonMean β Λ U F
  let Z := Real.log (partition β Λ U)
  have h₄ : ee (μ*N) * ee (Z+Y) ≤ squareSum d p.τ α μ := by
    refine le_trans (mul_le_mul_right h₃ _) (le_trans ?_ (ENNReal.le_tsum (f :=
      fun j : ℕ => ee (μ*j) * rewarded β α (Local.square 0 L) (N := j)
        (Gen.energy m n) (failures (ell m n t) p.τ)) N))
    have hsub : confs Λ N ⊆ confs (Local.square 0 L) N := fun x hx i => hΛ' (hx i)
    exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
  have h₅ := h₄.trans (hu' t ht L hL hL' σ hσ)
  rw [← ee_add] at h₅
  apply (ENNReal.mul_le_mul_iff_right
    (show ee (μ*N+Z) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    ENNReal.ofReal_ne_top).mp
  rw [← ee_add,add_assoc,← mul_assoc,← ee_add]
  refine h₅.trans (mul_le_mul_left (ee_mono ?_) _)
  unfold μ field Z U pressureTerm surplus
  linarith only [h₂,show 2/L*N = 2*N/L by ring]

end LJ.Exp.Finite.Exact
