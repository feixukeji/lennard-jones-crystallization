import LJExp.Atlas.Pressure.Marginals

/-! # A simultaneous interior coupling at every depth and every positive mass -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Stars Flag)

variable {m n tp : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 1500000 in
/-- On any deep square the discrepancy has bounded total Dirichlet energy on the
inner half, uniformly in the mass, the size of the system and the square.
The same coupling satisfies the uncentered estimate for every inner strip. -/
theorem wide_coupling (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η a B C₁ C₂ P C σ R q₀ : ℝ, ∃ N₀ : ℕ, 0 < k ∧ k ≤ 1/8 ∧
    0 < η ∧ η ≤ 1/2 ∧ 0 < a ∧ a ≤ 1 ∧ 0 < B ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < P ∧ 0 < C ∧ 0 < σ ∧
    4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
      (∀ i, K i ↔ i ∉ range e) → (∀ x j, T x (e j) = x j) → (∀ x, Labels.Locked K (T x)) →
      let F := model m n χ κ β (ell m n t) M s T
      let H := Kper m n χ κ β (ell m n t) M
      (∀ v x d, |work m n χ κ β (ell m n t) v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖) ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ C₁*squares x) ∧ (∀ x, 0 ≤ H x ∧ H x ≤ C₂*squares x) ∧
      (∀ x v, a*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x) ∧
      (∀ x v, a*gradSq v ≤ H (x+v)+H (x-v)-2*H x) ∧
      value H (mass M/2)/(M:ℝ)^2 = Vibration.free m n χ κ β (ell m n t) M ∧
      ∀ u : ℝ, 0 < u →
      SmoothEnergy (Euclidean.lift (potential F u)) ∧ SmoothEnergy (Euclidean.lift (potential H u)) ∧
      Pinned.Moments (potential F u) (32*Real.exp 1^2*(2/u)) ∧
      Pinned.Moments (potential H u) (32*Real.exp 1^2*(2/u)) ∧ potential H u = massive H u ∧
      ∀ (z : Flag I) (L : ℕ), 1 ≤ L → 16*(3*L) ≤ M → deep K y z.1 (100*(3*L:ℕ)+40) →
      let W := discrepancy s z T M
      ∃ μ, Coupled (prob (potential F u)) (prob (potential H u)) μ ∧ IsProbabilityMeasure μ ∧
        Mean μ (fun x => G (Gap.box (L/2)) (W x)) P ∧
        ∀ A N : ℕ, 1 ≤ N → N₀ ≤ N → A+1+2*N ≤ L →
          ∃ Y, Mean μ Y (C*(L:ℝ)^2/(u*((N:ℝ)^2*(N:ℝ)^σ)^2)) ∧
          ∀ x, G (Gap.box A) (W x) + u*sq (Gap.box A) (W x) ≤
            Y x + C/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) (W x) := by
  obtain ⟨k₁,e₁,c₁,C₁,R,q₀,hk₁,hk₈,he₁,he₁',hc₁,hC₁,hR,hq,hq₀,h₁⟩ :=
    wide_model_laws hn hm hχ htp
  obtain ⟨k₂,e₂,c₂,C₂,hk₂,he₂,_,hc₂,hC₂,h₂⟩ := torus_laws hn hm hχ htp
  obtain ⟨e₃,c,ε,he₃,hc,hε,hg⟩ := wide_form_short hn hm htp
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hg
  obtain ⟨k₃,B,hk₃,_,hB,hw⟩ := work_estimates hn hm hχ
    (ell_pos hn hm (one_pos.trans htp)) hε
  obtain ⟨σ,D,hσ,hD,hloss⟩ := loss_tail hn
  let a := min (min c₁ c₂) 1
  have ha : 0 < a := by unfold a; positivity
  let C := obsConst a * dualConst
  have hC : 0 < C := mul_pos (obsConst_pos ha) dualConst_pos
  have h₄ : 0 < 144 * obsConst (a/12) := mul_pos (by norm_num) (obsConst_pos (by positivity))
  obtain ⟨P,hP,hbound⟩ := gradient_bound N₀ (centeredCost_pos hB hC hD hc n) h₄
  refine ⟨min k₁ (min k₂ k₃),min e₁ (min e₂ e₃),a,B,C₁,C₂,P,rawCost B C D c n,σ,R,q₀,N₀,
    by positivity,(min_le_left _ _).trans hk₈,by positivity,(min_le_left _ _).trans he₁',
    ha,min_le_right _ _,hB,hC₁,hC₂,hP,rawCost_pos hB hC hD hc n,hσ,hR,hq,hq₀,?_⟩
  filter_upwards [h₁,h₂] with M hF hH
  intro inst κ β t hk hk' hb ht I J instI instJ y K q hq' hq'' hs s e T he hT hlock F H
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hk'
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have h₈ := h₁.trans hk₈
  have hq₁ := hq''.trans hq₀
  have hR' : 0 ≤ R := by linarith
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left
    ((min_le_right _ _).trans (min_le_left _ _)) _).trans ht.1,ht.2⟩
  have ht₃ : t ∈ Icc (1-e₃) tp := ⟨(sub_le_sub_left
    ((min_le_right _ _).trans (min_le_right _ _)) _).trans ht.1,ht.2⟩
  have ht₀ : 0 < t := by linarith [ht₁.1]
  have hl := ell_pos hn hm ht₀
  have hwork := hw hk h₃ hb (ell_lower hn hm ht₀ ht.2)
  obtain ⟨sf,nf,gf,pf⟩ := hF hk h₁ hb ht₁ hq' hq'' hs s e T he hT hlock
  obtain ⟨hvH,nh,gh,ph⟩ := hH hk h₂ hb ht₂
  have sh := torus_contDiff m n hχ hk h₈ hb hl M
  have gx (x v) : a*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x :=
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Intrinsic.gradient_nn s (T v))).trans (gf x v).1
  have gy (x v) : a*gradSq v ≤ H (x+v)+H (x-v)-2*H x :=
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (gradSq_nonneg v)).trans (gh x v)
  refine ⟨fun v => (hwork v).1,nf,nh,gx,gy,hvH,fun u hu => ?_⟩
  obtain ⟨sf',pf'⟩ := pf u hu
  obtain ⟨heq,sh',ph'⟩ := ph u hu
  rw [← heq] at sh' ph'
  refine ⟨sf',sh',pf',ph',heq,?_⟩
  intro z L hL hM hz W
  obtain ⟨E,hi,hf⟩ := exists_chart s hs hq₁ hR' hz e he
  have nF : ∀ x, 0 ≤ F x := fun x => (nf x).1
  have nH : ∀ x, 0 ≤ H x := fun x => (nh x).1
  obtain ⟨μ,hμ,hprob,hscore⟩ := sync E (torChart hM) hu sf sh nF nH sf' sh' pf' ph'
  obtain ⟨hX,hY⟩ := marginal_steps s T hs hq₁ hR' hμ hu sf.continuous nF pf'
    sh.continuous nH ph' ha gx gy hlock
  have hz' : deep K y z.1 (100*L+40) := hz.mono (by push_cast; linarith)
  obtain ⟨hbase,hv⟩ := marginal_square s T hs hq₁ hR' hμ hu sf.continuous nF pf'
    sh.continuous nH ph' ha gx gy hz' hL (by omega)
  refine ⟨μ,hμ,hprob,hbound hL (discrepancy_meas s z T M) hbase hv ?_,?_⟩
  · intro A N hn' hn₀ ha' h
    refine centered_step hB hC hD hc hu hn' h (hloss M N hn') ?_ hσ ha'
    intro r E' b hr hE habs hmean
    exact interior s hs hq₁ hR' hz e T he hT hlock E hi hf hM hn hχ hk h₈ hb hl
      hB hC hc hu hwork hX hY hscore hn' h (hN₀ N hn₀ M (by omega) t ht₃) hr hE habs hmean
  intro A N hn' hn₀ h
  refine raw_step hB hC hD hc hu hn' (hloss M N hn') ?_
  intro r E' b hr hE habs hmean
  exact interior s hs hq₁ hR' hz e T he hT hlock E hi hf hM hn hχ hk h₈ hb hl
    hB hC hc hu hwork hX hY hscore hn' h (hN₀ N hn₀ M (by omega) t ht₃) hr hE habs hmean

theorem square_coupling (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k P C σ R q₀ : ℝ, ∃ N₀ : ℕ, 0 < k ∧ k ≤ 1/8 ∧ 0 < P ∧ 0 < C ∧ 0 < σ ∧
    4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc 1 tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
      (∀ i, K i ↔ i ∉ range e) → (∀ x j, T x (e j) = x j) → (∀ x, Labels.Locked K (T x)) →
      ∀ (z : Flag I) (L : ℕ), 1 ≤ L → 16*(3*L) ≤ M → deep K y z.1 (100*(3*L:ℕ)+40) →
      ∀ u : ℝ, 0 < u →
      let F := model m n χ κ β (ell m n t) M s T
      let H := Kper m n χ κ β (ell m n t) M
      let W := discrepancy s z T M
      ∃ μ, Coupled (prob (potential F u)) (prob (potential H u)) μ ∧ IsProbabilityMeasure μ ∧
        Mean μ (fun x => G (Gap.box (L/2)) (W x)) P ∧
        ∀ A N : ℕ, 1 ≤ N → N₀ ≤ N → A+1+2*N ≤ L →
          ∃ Y, Mean μ Y (C*(L:ℝ)^2/(u*((N:ℝ)^2*(N:ℝ)^σ)^2)) ∧
          ∀ x, G (Gap.box A) (W x) + u*sq (Gap.box A) (W x) ≤
            Y x + C/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) (W x) := by
  obtain ⟨k,η,_,_,_,_,P,C,σ,R,q₀,N₀,hk,h₈,hη,_,_,_,_,_,_,hP,hC,hσ,hR,hq,hq',h⟩ :=
    wide_coupling hn hm hχ htp
  refine ⟨k,P,C,σ,R,q₀,N₀,hk,h₈,hP,hC,hσ,hR,hq,hq',?_⟩
  filter_upwards [h] with M hM
  intro inst κ β t ha hb hd ht I J instI instJ y K q h₁ h₂ hs s e T he hT hl z L hL hML hz u hu
  obtain ⟨_,_,_,_,_,_,hu'⟩ := hM ha hb hd (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2⟩)
    h₁ h₂ hs s e T he hT hl
  exact (hu' u hu).2.2.2.2.2 z L hL hML hz

end LJ.Exp.Atlas.Pressure
