import LJExp.Finite.Exact.Bands

/-! # Transfer of the residual to the three defect fractions -/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite
open Low (Site)
open Dictionary Exact

def Exact.perFraction (m n R ε : ℝ) (v w : Site) {N : ℕ} (x : Fin N → Plane) :=
  (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε (lift m n v w x) (i,0)} : ℝ) / N

private lemma scale_mean {A B K C D α E d : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hK : 0 ≤ K) (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hc : K*(2*(4*A+C+α+2)/α)+B ≤ D) (hB : 0 ≤ B) :
    K*(2*(4*A+C*(1+d)+α+2)/α)*E + B*E ≤ D*((1+d)*E) := by
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (1+d)*E by positivity)
  have h₃ : 0 ≤ K*(2*(4*A+α+2)/α)*d*E := by positivity
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₃,show 0 ≤ B*d*E by positivity]

set_option maxHeartbeats 500000 in
/-- All parameters, including the dictionary and the stress bound, can
be chosen before the temperature and the particle number. The relative
loss is independent of the density and the container. -/
theorem canonical_rates {m n tp k R ε : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp)
    (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/50 ∧ ∀ b : ℝ, 0 < b → b ≤ q →
    ∃ r τ : ℝ, 10 ≤ r ∧ 0 < τ ∧
    ∀ p : Geometry, p.τ₀ = b → p.q ≤ q → r ≤ p.r → p.τ ≤ τ → p.δ/(1-p.δ) ≤ κ →
    ∀ J : ℝ, 0 < J → ∃ η₀ α₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < α₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      let d := jointLoss m n (tp+1) η β p χ κ α J
      (∀ u : ℝ, 1 ≤ u → 0 ≤ d u ∧ β*bn n u*d u ≤ C) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 → ∀ N : ℕ, 1 ≤ N →
        ∀ Λ : Set Plane, Local.HardBox ρ k N Λ →
        let u := min (cap α β) √N
        canonMean β Λ (N := N) (Gen.energy m n)
          (fun x => (Gen.nDefective (Gen.spacing m n) R ε x:ℝ)/N) ≤
            C*((1+d u)*bn n u)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ v w : Site, (Low.dt v w).natAbs = N →
        let u := min (cap α β) (max 1 (wPer m n v w))
        canonMean β (perDom m n v w) (N := N) (perE m n v w) (perFraction m n R ε v w) ≤
          C*((1+d u)*bn n u)) ∧
      (∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane,
        MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
        ∀ short : Bool, ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
        let ℓ := ell m n t
        canonMean β Λ (N := S.card) (frozenE m n ℓ S) (frozenDef m n ℓ R ε S) ≤
          C*(error short n u ℓ S Λ + d u*bn n u)) := by
  have ha := Gen.spacing_pos hn hm
  have ha' := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨t₁,K₁,ht₁,ht₁',hK₁,g₁⟩ := propagate_hard ha hR hε
  obtain ⟨t₂,K₂,ht₂,_,hK₂,g₂⟩ := propagate_periodic ha hR hε
  obtain ⟨t₃,K₃,B,ht₃,_,hK₃,hB,g₃⟩ := propagate_frozen ha hR hε
  let τ := min t₁ (min t₂ t₃)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1/50 := (min_le_left _ _).trans ht₁'
  obtain ⟨θ₁,A₁,b₁,hθ₁,hA₁,_,h₁⟩ := hard_comparison hn hm hk ht ht'
  obtain ⟨θ₂,A₂,b₂,hθ₂,hA₂,hb₂,h₂⟩ := periodic_comparison hn hm ht ht'
  obtain ⟨θ₃,A₃,b₃,hθ₃,hA₃,_,h₃⟩ := frozen_comparison hn hm ha' ht ht'
  let L := 4*(4*(A₁+A₂+A₃)+1)
  let θ := min θ₁ (min θ₂ θ₃)
  obtain ⟨k₀,hk₀,h⟩ := canonical_bands hn hm hχ htp hk ht
    (show 0 < θ by unfold θ; positivity) (show 0 < L by unfold L; positivity)
  refine ⟨k₀,hk₀,?_⟩
  intro κ hκ hκ'
  obtain ⟨q,hq,hq',h'⟩ := h κ hκ hκ'
  refine ⟨q,hq,hq',?_⟩
  intro b hb hb'
  obtain ⟨r,hr,h''⟩ := h' b hb hb'
  refine ⟨r,τ/2,hr,half_pos ht,?_⟩
  intro p hpb hpq hpr hpt hpk J hJ
  obtain ⟨e,a,C,he,he',ha₀,hθ,hC,hcore⟩ := h'' p hpb hpq hpr hpt hpk J hJ
  refine ⟨e,a,he,he',ha₀,?_⟩
  intro η hη hη' α hα hα'
  have hθ' := hα'.trans hθ
  simp only [θ,le_min_iff] at hθ'
  let D₁ := K₁*(2*(4*A₁+C+α+2)/α)
  let D₂ := K₂*(2*(4*A₂+C+α+2)/α)
  let D₃ := K₃*(2*(4*A₃+C+α+2)/α)+B
  let D := max C (max D₁ (max D₂ D₃))
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  obtain ⟨hd₀,hd₁,hd₂,hd₃⟩ := show C ≤ D ∧ D₁ ≤ D ∧ D₂ ≤ D ∧ D₃ ≤ D by
    simpa only [D,max_le_iff] using (le_refl D : D ≤ D)
  obtain ⟨b₀,h₀⟩ := eventually_atTop.mp (hcore η hη hη' α hα hα')
  refine ⟨D,max 1 (max b₀ (max b₁ (max b₂ b₃))),hD,le_max_left _ _,?_⟩
  intro β hβ d
  simp only [max_le_iff] at hβ
  obtain ⟨hβ₁,hd,hh,hp,hf⟩ := h₀ β hβ.2.1
  have hβ₀ := one_pos.trans_le hβ₁
  have hcap := one_le_cap hα hβ₀
  refine ⟨fun u hu => ⟨(hd u hu).1,(hd u hu).2.trans hd₀⟩,?_,?_,?_⟩
  · intro ρ hρ hρ' N hN Λ hΛ u
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hn₀ := one_pos.trans_le hn'
    have hu : 1 ≤ u := le_min hcap (Real.one_le_sqrt.mpr hn')
    have hw : u ≤ √N := min_le_right _ _
    have he := bn_pos n hu
    have hsize : 1 ≤ β*N*bn n u := by
      have h₄ := hw.trans ((Real.sqrt_le_iff.mpr ⟨hn₀.le,by nlinarith⟩).trans
        (le_mul_of_one_le_left hn₀.le hβ₁))
      have hu' := one_pos.trans_le hu
      exact (show (1:ℝ) = u*(1/u) by field_simp).le.trans
        (mul_le_mul h₄ (inv_le_bn n hu) (by positivity) (by positivity))
    have hd' : 0 ≤ d u := (hd u hu).1
    have hc := hh ρ hρ hρ' N hN Λ hΛ u hu (min_le_left _ _) hw
    have hT := h₁ β hβ.2.2.1 ρ hρ hρ' N hN Λ hΛ u hu hw
    have cmp := hT.compare_core hα hθ'.1
      (show 0 < C*(1+d u) by positivity) (L := L) (by unfold L; linarith) hsize (fun _ => hc)
    have h₄ := cmp.mean (B := 0) (f := fun x => (Gen.nDefective (Gen.spacing m n) R ε x:ℝ)/N)
      hα hβ₀ hN hK₁.le hT.meas hT.bounds (fun _ => by positivity) (ae_of_all _ fun x => by
        rw [div_mul_cancel₀ _ hn₀.ne',add_zero]
        exact (g₁ x).trans (mul_le_mul_of_nonneg_left (hex_antitone _ _ (min_le_left _ _)) hK₁.le))
    rw [zero_div,add_zero] at h₄
    have h₅ := scale_mean hA₁ hα hK₁.le hd' he.le (C := C) (D := D)
      (B := 0) (by rw [add_zero]; exact hd₁) le_rfl
    rw [zero_mul,add_zero] at h₅
    exact h₄.trans h₅
  · intro N hN v w hdet u
    have hn₀ : (0:ℝ) < N := by exact_mod_cast hN
    have hu : 1 ≤ u := le_min hcap (le_max_left _ _)
    have hw : u ≤ max 1 (wPer m n v w) := min_le_right _ _
    have he := bn_pos n hu
    have hd' : 0 ≤ d u := (hd u hu).1
    have hsize : 1 ≤ β*N*bn n u := (period_size ha hN hdet hu hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb₂.trans hβ.2.2.2.1) hn₀.le) he.le)
    have hT := h₂ β hβ.2.2.2.1 N hN v w hdet u hu hw
    have cmp := hT.compare_core hα hθ'.2.1 (show 0 < C*(1+d u) by positivity)
      (L := L) (by unfold L; linarith) hsize (fun hsmall => by
        have hgt : 1 < u := hu.lt_of_ne (fun e => by rw [← e,bn_one] at hsmall
                                                     exact hsmall.not_ge (div_le_self zero_le_one hβ₁))
        exact hp N hN v w hdet u hgt (min_le_left _ _) hw)
    have h₄ := cmp.mean (B := 0) (f := perFraction m n R ε v w)
      hα hβ₀ hN hK₂.le hT.meas hT.bounds (fun _ => by unfold perFraction; positivity)
      (ae_of_all _ fun x => by
        rw [perFraction,div_mul_cancel₀ _ hn₀.ne',add_zero]
        exact (g₂ v w x).trans (mul_le_mul_of_nonneg_left
          (hex_antitone _ _ ((min_le_right _ _).trans (min_le_left _ _))) hK₂.le))
    have h₅ := scale_mean hA₂ hα hK₂.le hd' he.le (C := C) (D := D)
      (B := 0) (by rw [add_zero]; exact hd₂) le_rfl
    simp only [zero_div,zero_mul,add_zero] at h₄ h₅
    exact h₄.trans h₅
  intro t ht S hS Λ hΛm hΛ short u hu hc ℓ
  have hN := Finset.card_pos.mpr hS
  have hn₀ : (0:ℝ) < S.card := by exact_mod_cast hN
  have hd' : 0 ≤ d u := (hd u hu).1
  have hℓ : ell m n tp ≤ ℓ := Vibration.ell_lower hn hm (one_pos.trans_le ht.1) ht.2
  let E := error short n u ℓ S Λ
  have he : (bdry S:ℝ)/S.card ≤ E := by
    refine (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_pow₀ hu : (1:ℝ) ≤ u^2)) hn₀.le).trans ?_
    unfold E error
    exact (le_add_of_nonneg_left (bn_pos n hu).le).trans
      (le_add_of_nonneg_right (by split <;> positivity))
  have he' : 0 ≤ E := le_trans (by positivity) he
  have he₀ : 0 < E := by
    have := bn_pos n hu
    unfold E error
    split <;> positivity
  have hd₄ : 0 ≤ d u*bn n u/E := div_nonneg (mul_nonneg hd' (bn_pos _ hu).le) he'
  have hsize : 1 ≤ β*S.card*E := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hβ₁
      ((show (1:ℝ) ≤ bdry S by exact_mod_cast bdry_pos hS).trans
        (by rw [mul_comm]; exact (div_le_iff₀ hn₀).mp he))
  have hT := h₃ β hβ.2.2.2.2 ℓ hℓ (ell_le hn hm ht.1) S hS Λ hΛm hΛ E he'
  have cmp := hT.compare_core hα hθ'.2.2 (show 0 < C*(1+d u*bn n u/E) by positivity)
    (L := L) (by unfold L; linarith) hsize (fun _ => hf t ht S hS Λ hΛm hΛ short u hu hc)
  have h₄ := cmp.mean (B := B*bdry S) (f := frozenDef m n ℓ R ε S)
    hα hβ₀ hN hK₃.le hT.meas hT.bounds (fun _ => by unfold frozenDef; positivity) (by
      filter_upwards [ae_restrict_mem hT.ens.measBox] with x hx
      rw [frozenDef,div_mul_cancel₀ _ hn₀.ne']
      exact (g₃ ℓ (ha'.trans_le hℓ) S Λ hΛ x hx).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hex_antitone _ _
          ((min_le_right _ _).trans (min_le_right _ _))) hK₃.le) le_rfl))
  have h₅ := scale_mean hA₃ hα hK₃.le hd₄ he' (C := C) (D := D) (B := B) hd₃ hB
  rw [add_mul (1:ℝ) _ E,one_mul,div_mul_cancel₀ _ he₀.ne'] at h₅
  rw [mul_div_assoc B] at h₄
  exact h₄.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB)).trans h₅)

end LJ.Exp.Finite
