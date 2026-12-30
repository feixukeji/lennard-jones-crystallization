import LJExp.Finite.Exact.Wall

/-! # Canonical trial at every feasible hard-wall reference density -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site sites HF LZ)
open LowStatement (partition)
open Pinned (ee ee_mono)
open Local (HardBox)

variable {S : Finset Site} {Λ : Set Plane} {N : ℕ} {a ℓ k ρ κ m n t tp β u D : ℝ}
  {χ : ℝ → ℝ}

lemma wall_insert (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, 2*a ≤ ℓ → ∀ κ : ℝ, 0 < κ → κ ≤ 1/400 →
    ∀ β D δ : ℝ, 0 < β → 0 < D → 0 ≤ δ → δ ≤ 1/4 →
    ∀ {ρ k : ℝ}, 0 < ρ → ∀ {N : ℕ}, 1 ≤ N → ∀ {Λ : Set Plane}, HardBox ρ k N Λ →
    ∀ τ : Plane, ∀ S : Finset Site, S.card = N →
    (∀ i ∈ S, Metric.closedBall (τ + triPoint (ℓ*(1-δ)) i) (ℓ/4) ⊆ Λ) →
      trial m n κ β ℓ a D ∅ S ≤ ee (LZ Λ (N := N) (Gen.energy m n)
        (N * Gen.latEnergy m n ℓ + K*N*δ) β) := by
  obtain ⟨K,hK,h⟩ := wall_energy hn hm ha
  refine ⟨K,hK,?_⟩
  intro ℓ hℓ κ hk hk' β D δ hb hD hδ hδ' ρ k hρ N hN Λ hΛ τ U hu hball
  let b := ℓ*(1-δ)
  let r := N * Gen.latEnergy m n ℓ + K*N*δ
  have hl : 0 < ℓ := by linarith
  have hb₁ : ℓ/2 ≤ b := by unfold b; nlinarith
  have hb₂ : b ≤ ℓ := by unfold b; nlinarith
  have hb₀ : 0 < b := by linarith
  have hB (i : Site) (hi : i ∈ U) : Metric.closedBall (τ + triPoint b i) (b/4) ⊆ Λ :=
    (Metric.closedBall_subset_closedBall (by linarith : b/4 ≤ ℓ/4)).trans (hball i hi)
  have he := Low.hard_ens hn hm hρ hN hΛ r
  let g := fun x : U → Plane => ee (-β*(HF m n x-r))
  have h₁ := unlabel (by positivity : 0 < 2*κ) (by linarith) hb₀ τ g
    (fun σ x => by unfold g; rw [Low.HF_comp]) (Λ := Λ) (ae_of_all _ fun _ => id)
    (wall_fit hb₀ (by linarith : 2*κ ≤ 1/200) hΛ.convex hB)
  rw [ee,← he.lintegral_eq hb.le]
  have h₂ := Low.lint_equiv (Fintype.equivOfCardEq ((Fintype.card_coe U).trans
    (hu.trans (Fintype.card_fin N).symm))) Λ (fun x : Fin N → Plane => ee (-β*(HF m n x-r)))
  simp only [Low.HF_comp] at h₂
  rw [hu] at h₁
  have h₃ : (∫⁻ x in {x : U → Plane | ∀ i, x i ∈ Λ}, g x) =
      ∫⁻ x in LowStatement.confs Λ N, ee (-β*(Gen.energy m n x-r)) := by
    simp only [Low.HF_energy hn hm] at h₂
    exact h₂.symm
  rw [h₃] at h₁
  refine le_trans ?_ h₁
  refine le_trans (setLIntegral_mono' (safe_measurable κ ℓ ∅ U) ?_)
    (lintegral_mono_set (fun v hv => compressed_safe hl hb₁ hk hv))
  intro v hv
  refine ee_mono (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hb.le))
  have h₄ := h ℓ hℓ κ (by linarith) δ hδ hδ' τ U v hv
  rw [hu] at h₄
  unfold cost
  rw [hu]
  unfold r b
  linarith only [h₄,mul_nonneg hD.le (Low.bdS_nonneg n a U)]

private lemma large_trial (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hk : 0 < k) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α β₀ : ℝ, 0 < α ∧ 1 ≤ β₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc (1-η₀) tp, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n t →
    ∀ Λ : Set Plane, HardBox ρ k N Λ → ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
      Real.exp (N * Comparison.siteFree m n χ κ β t - C*β*N*bn n u) ≤
        partition β Λ (N := N) (Gen.energy m n) := by
  let a := ell m n tp/2
  have ha : 0 < a := half_pos (ell_pos hn hm (by linarith))
  obtain ⟨k₀,η,C,D,hk₀,_,hη,hη',hC,hD,_,h⟩ := lattice_trial hn hm hχ htp
  obtain ⟨c,L,hc,hL,hs⟩ := variable_sites (show 0 < 2*a by positivity) hk
  obtain ⟨K,hK,hw⟩ := wall_insert hn hm ha
  obtain ⟨B,hB,hbd⟩ := exterior hn ha
  refine ⟨min k₀ (1/400),η,C*(B*(1+2*L)+1)+K*c,by positivity,hη,hη',by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨α,b,hα,hb,ht⟩ := h κ hκ (hκ'.trans (min_le_left _ _))
  refine ⟨α,b,hα,hb,?_⟩
  filter_upwards [hs,eventually_ge_atTop 1] with N hs' hN β hβ t htr ρ hρ hd Λ hΛ u hu hu' hsize
  let ℓ := ell m n t
  have hβ' := zero_lt_one.trans_le (hb.trans hβ)
  have ht₀ : 0 < t := by linarith [htr.1]
  have hal : 2*a ≤ ℓ := by
    unfold a; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Vibration.ell_lower hn hm ht₀ htr.2
  have hρa : √3/2*ℓ^2 ≤ 1/ρ := by
    have h₀ := one_div_le_one_div_of_le hρ hd
    simpa [rT,ℓ] using h₀
  obtain ⟨τ,S,hSN,hball,hx,hy⟩ := hs'.2 ℓ hal ρ hρ hρa Λ hΛ
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h₁ := ht β hβ t htr false u hu hu' S hne ∅
  have h₂ := Pinned.ee_le (h₁.trans (hw ℓ hal κ hκ (hκ'.trans (min_le_right _ _)) β D
    (c/√N) hβ' hD (by positivity) hs'.1 hρ hN hΛ τ S hSN hball))
  simp only [hSN,marked,Bool.false_eq_true,ite_false,mem_empty_iff_false,Finset.filter_false,
    Finset.card_empty,Nat.cast_zero,add_zero,LZ,ℓ,latEnergy_ell hn hm ht₀] at h₂
  have h₃ := hbd a le_rfl S _ (by positivity) hx hy _ hu
  rw [hSN] at h₃
  have h₄ : u * √(N:ℝ) ≤ N := (mul_le_mul_of_nonneg_right hsize
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have h₅ : c/√N ≤ c*bn n u := by
    rw [show c / √N = c * (1/√N) by ring]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (zero_lt_one.trans_le hu)
      hsize).trans (inv_le_bn n hu)) hc.le
  have hp := (Low.hard_ens hn hm hρ hN hΛ 0).partition_pos hβ'.le
  rw [← Real.le_log_iff_exp_le hp,Comparison.siteFree]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (mul_pos hC hβ').le,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*C*β*B*L*bn n u from
      mul_nonneg (by positivity) (bn_pos _ hu).le),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ β*K*N by positivity)]

/-- For a hard box one may choose the reference spacing *after* the
temperature and density. The quantifier covers the expanded phase. -/
theorem hard_trial_lower (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hk : 0 < k) :
    ∃ κ₀ η₀ : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α C β₀ : ℝ, 0 < α ∧ 0 < C ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc (1-η₀) tp, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ρ ≤ rT m n t →
    ∀ N : ℕ, 1 ≤ N → ∀ Λ : Set Plane, HardBox ρ k N Λ →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ √N →
      Real.exp (N * Comparison.siteFree m n χ κ β t - C*β*N*bn n u) ≤
        partition β Λ (N := N) (Gen.energy m n) := by
  obtain ⟨k₁,e₁,C,hk₁,he₁,he₁',hC,h⟩ := large_trial hn hm hχ htp hk
  obtain ⟨k₂,e₂,A,hk₂,he₂,_,hA,hf⟩ := Reference.bounded hn hm hχ htp
  obtain ⟨B,b,hB,hb,hsmall⟩ := hard_lower_all hn hm hk
  refine ⟨min k₁ k₂,min e₁ e₂,lt_min hk₁ hk₂,lt_min he₁ he₂,(min_le_left _ _).trans he₁',?_⟩
  intro κ hκ hκ'
  obtain ⟨α,b',hα,hb',hlarge⟩ := h κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hlarge
  let E := |Gen.e m n| * (m*tp/(m-n)) + |Gen.e m n|
  have hn₀ : 0 < n := by linarith
  have hm₀ := hn₀.trans hm
  have htp₀ := zero_lt_one.trans htp
  have hmn := sub_pos.mpr hm
  have hE : 0 ≤ E := by unfold E; positivity
  let G := C+B+(A+B+E)*√N₀
  have hG : 0 < G := by unfold G; positivity
  refine ⟨α,G,max b b',hα,hG,hb.trans (le_max_left _ _),?_⟩
  intro β hβ t ht ρ hρ hρ' hd N hN Λ hΛ u hu hcap hw
  have hb₁ := (le_max_left _ _).trans hβ
  have hb₂ := (le_max_right _ _).trans hβ
  have hb₃ := hb.trans hb₁
  have hp := zero_lt_one.trans_le hb₃
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  have hbn := bn_pos n hu
  have hmul : 0 ≤ β*N*bn n u := by positivity
  by_cases hge : N₀ ≤ N
  · refine (Real.exp_le_exp.mpr ?_).trans (hN₀ _ hge β hb₂ t ht₁ ρ hρ hd Λ hΛ u hu hcap hw)
    have hle : C ≤ G := (le_add_of_nonneg_right hB.le).trans (le_add_of_nonneg_right (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hle hmul]
  have h₁ := hsmall β hb₁ ρ hρ hρ' N hN Λ hΛ
  have h₂ := (abs_le.mp (hf hκ (hκ'.trans (min_le_right _ _)) hp ht₂)).2
  have h₃ : Gen.e m n - eT m n t ≤ E := by
    have ht₀ : 0 < t := by linarith [ht₁.1]
    have h₄ := mul_le_mul_of_nonneg_left ht.2 hm₀.le
    have h₅ : -(m*tp/(m-n)) ≤ (n*t^(m/n)-m*t)/(m-n) := by
      rw [← neg_div,div_le_div_iff_of_pos_right hmn]
      linarith [show 0 ≤ n*t^(m/n) by positivity]
    unfold E eT
    linarith only [mul_le_mul_of_nonneg_left h₅ (abs_nonneg (Gen.e m n)),le_abs_self (Gen.e m n)]
  have h₄ : 1 ≤ √N₀ * bn n u := by
    have h₅ := hw.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge hge)))
    have hu' := zero_lt_one.trans_le hu
    exact (show (1:ℝ) = u*(1/u) by field_simp).le.trans
      (mul_le_mul h₅ (inv_le_bn _ hu) (by positivity) (by positivity))
  have h₅ : B * β * N * bn n √N ≤ B*β*N*bn n u :=
    mul_le_mul_of_nonneg_left (bn_antitone hn hu hw) (by positivity)
  have hz := (Low.hard_ens hn hm hρ hN hΛ 0).partition_pos hp.le
  rw [← Real.le_log_iff_exp_le hz,Comparison.siteFree]
  unfold LZ at h₁
  unfold G
  linarith only [h₁,h₅,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ β*N by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (A+B+E)*β*N by positivity),
    mul_le_mul_of_nonneg_left hb₃ (show 0 ≤ (A+B)*N by positivity),mul_nonneg hC.le hmul]

end LJ.Exp.Finite.Exact
