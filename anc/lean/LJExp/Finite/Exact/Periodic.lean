import LJExp.Finite.Exact.Frozen
import LJExp.Finite.Periodic

/-! # Canonical trial with all periodic images and an arbitrary input basis -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site Reps sites rp dcy bdS)
open LowStatement (partition torusEnergy TorusCell pot)
open Pinned (ee ee_mono)

variable {m n a ℓ κ β D tp u : ℝ} {χ : ℝ → ℝ} {S : Finset Site} {Γ : AddSubgroup Site}

lemma short_reps (hl : 0 < Gen.spacing m n) :
    ∃ K : ℝ, 0 < K ∧ ∀ b₁ b₂ : Site, (periods b₁ b₂).index ≠ 0 →
      ∀ u : ℝ, 1 ≤ u → u ≤ max 1 (wPer m n b₁ b₂) →
      ∃ S : Finset Site, Reps (periods b₁ b₂) S ∧ u * bdry S ≤ K * (periods b₁ b₂).index := by
  obtain ⟨K,hK,hbd⟩ := Low.bdr_rim one_pos zero_le_one
  let L := 1 + Gen.spacing m n
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(K+1)*12*L,by positivity,fun b₁ b₂ hΓ u hu hw => ?_⟩
  let Γ := periods b₁ b₂
  obtain ⟨g,hg,h,hh,hg₀,hh₀,hd,hqq,hs⟩ := Low.exists_reduced Γ hΓ
  let G := triPoint 1 g
  let H := triPoint 1 h
  have hi := independent one_pos hd
  have hfin : {p : Site | triPoint 1 p ∈ Low.pgram G H}.Finite := by
    refine (Low.finite_sites_ball one_pos 0 (‖G‖ + ‖H‖) (by positivity)).subset ?_
    rintro p ⟨s,t,hs',ht,hp⟩
    rw [Set.mem_ofPred_eq,zero_sub,norm_neg,hp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg hs'.1]; exact mul_le_of_le_one_left (norm_nonneg _) hs'.2.le
    · rw [norm_smul,Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  let S := hfin.toFinset
  have hSm (p) : p ∈ S ↔ triPoint 1 p ∈ Low.pgram G H := hfin.mem_toFinset
  have hrep : Reps Γ S := by
    intro p
    obtain ⟨z,hz,huz⟩ := Low.pgram_fund hi (triPoint 1 p)
    rw [← Low.tri_comb,← Low.triPoint_add'] at hz
    refine ⟨p + (z.1 • g + z.2 • h), ⟨(hSm _).mpr hz,?_⟩,?_⟩
    · rw [add_sub_cancel_left]; exact Γ.add_mem (Γ.zsmul_mem hg _) (Γ.zsmul_mem hh _)
    · rintro s ⟨hsS,hsp⟩
      obtain ⟨i,j,hij⟩ := hs _ hsp
      have e : s = p + (i • g + j • h) := by rw [← hij]; abel
      have h₁ := (hSm _).mp hsS
      rw [e,Low.triPoint_add',Low.tri_comb] at h₁
      have h₂ := huz (i,j) h₁
      rw [e,← h₂]
  obtain ⟨J,hJ,hrim⟩ := Low.pgram_rim hi
  have h₁ : ‖G‖ * ‖H‖ ≤ Γ.index := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hq : (Low.qf g:ℝ) * Low.qf h ≤ (Low.dt g h:ℝ)^2 := by exact_mod_cast hqq
    rw [mul_pow,Low.norm_sq_tri,Low.norm_sq_tri,Low.index_eq Γ hg hh hd hs,Nat.cast_natAbs,
      Int.cast_abs,sq_abs]
    simpa only [one_pow,one_mul] using hq
  have h₂ (p : Site) (hp : p ∈ Γ) (hn : p ≠ 0) : u ≤ L*‖triPoint 1 p‖ := by
    have h₃ := period_length (m := m) (n := n) hp hn
    rw [Gen.triPoint_one_norm _ hl] at h₃
    unfold L
    refine hw.trans (max_le ?_ ?_)
    · linarith [Low.norm_triPoint_pos one_pos hn,mul_nonneg hl.le (norm_nonneg (triPoint 1 p))]
    · linarith [norm_nonneg (triPoint 1 p)]
  have h₃ : u * ‖G‖ ≤ L * Γ.index :=
    (mul_le_mul_of_nonneg_right (h₂ h hh hh₀) (norm_nonneg _)).trans
      ((le_of_eq (by ring : L*‖H‖*‖G‖ = L*(‖G‖*‖H‖))).trans (mul_le_mul_of_nonneg_left h₁ hL.le))
  have h₄ : u * ‖H‖ ≤ L * Γ.index := (mul_le_mul_of_nonneg_right (h₂ g hg hg₀)
    (norm_nonneg _)).trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₁ hL.le))
  have hu₀ := zero_le_one.trans hu
  have h₅ : u ≤ L*Γ.index := (le_mul_of_one_le_right hu₀ (Low.norm_triPoint_pos one_pos hg₀)).trans h₃
  have h₆ : u * J.card ≤ 12 * L * Γ.index := by
    have hJ' : (J.card:ℝ) ≤ 2*(‖G‖+‖H‖)+8 := hJ
    linarith only [mul_le_mul_of_nonneg_left hJ' hu₀,h₃,h₄,h₅]
  refine ⟨S,hrep,?_⟩
  rw [bdry_eq]
  linarith only [mul_le_mul_of_nonneg_left (hbd _ J hrim S hSm) hu₀,
    mul_le_mul_of_nonneg_left h₆ hK, mul_nonneg hL.le (Nat.cast_nonneg (α := ℝ) Γ.index)]

lemma periodic_fit (hl : 0 < ℓ) (hk : κ ≤ 1/200)
    (v : S → Plane) (hv : v ∈ safe κ ℓ ∅ S) (i : S) : (ref ℓ 0 S + v) i ∈ Low.fundD ℓ S := by
  rw [Pi.add_apply,ref,zero_add]
  let y := triPoint ℓ i.val+v i
  obtain ⟨q,hq,-⟩ := Low.cell0_unique hl y
  by_cases h : q ∈ S
  · exact ⟨q,h,hq⟩
  refine Low.fundD_near hl S i.2 ?_
  have h₁ := (hv.2.1 i q (Or.inl h)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (triPoint ℓ i.val) y (triPoint ℓ q)
  rw [norm_sub_rev _ y,show y-triPoint ℓ i.val = v i by unfold y; abel,← Low.triPoint_sub'] at h₂
  linarith only [h₁,h₂,Low.cell0_norm hl hq,hl]

lemma periodic_energy (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hk : κ ≤ 1/200) (hD : 0 < D)
    (hc : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (hS : Reps Γ S) (v : S → Plane) (hv : v ∈ safe κ ℓ ∅ S) :
    torusEnergy m n ℓ Γ (ref ℓ 0 S + v) - S.card * Gen.latEnergy m n ℓ ≤ cost m n ℓ a D S v := by
  have hl : 0 < ℓ := by linarith
  let y := sites ℓ S + v
  let f := fun i q => pot m n (y i - (y (rp hS q) + triPoint ℓ (q - (rp hS q).1)))
  have h₁ (i : S) (q : Site) (hq : q ∉ S) :
      f i q ≤ D * dcy n (triPoint a i.val - triPoint a q) := by
    refine hc i.val q (fun e => hq (e ▸ i.2)) _ ?_
    let j := rp hS q
    let r := j.val - (q - i.val)
    have hr : r ∉ S := by
      intro hr'
      have hmem : q - j.val ∈ Γ := by
        unfold j
        rw [← Low.eS_symm_snd hS]; exact ((Low.eS hS).symm q).2.2
      have he := (hS i.val).unique (y₁ := r) (y₂ := i.val)
        ⟨hr',by rw [show r - i.val = -(q-j.val) by unfold r; abel]; exact Γ.neg_mem hmem⟩
        ⟨i.2,by rw [sub_self]; exact Γ.zero_mem⟩
      have hj : q = j.val := by rw [show j.val = r+(q-i.val) by unfold r; abel,he]; abel
      exact hq (hj.symm ▸ j.2)
    have h₂ := (hv.2.1 j r (Or.inl hr)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    rw [show j.val-r = -(i.val-q) by unfold r; abel,Local.triPoint_neg,norm_neg] at h₂
    have h₃ := (hv.2.1 i q (Or.inl hq)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    have h₄ : 2*‖triPoint a (i.val-q)‖ ≤ ‖triPoint ℓ (i.val-q)‖ := by
      rw [Gen.triPoint_one_norm _ ha,Gen.triPoint_one_norm _ hl,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hal (norm_nonneg _)
    have he : y i - (y j + triPoint ℓ (q-j.val)) = triPoint ℓ (i.val-q) + (v i-v j) := by
      simp only [y,sites,Pi.add_apply,Low.triPoint_sub']; abel
    rw [he]
    have h₅ := norm_sub_le (triPoint ℓ (i.val-q) + (v i-v j)) (v i-v j)
    rw [add_sub_cancel_right] at h₅
    linarith only [h₂,h₃,h₄,h₅,norm_sub_le (v i) (v j),norm_nonneg (triPoint ℓ (i.val-q))]
  have h₂ (i : S) : ∑' q, f i q ≤ ∑ j, Gen.V m n ‖y i-y j‖ +
      D * ∑' q : {p : Site // p ∉ S}, dcy n (triPoint a i.val-triPoint a q.val) := by
    have hs : Summable (f i) := Low.summable_row hn hm hl hS y i
    have h₃ : (∑ j : S, f i j.1) = ∑ j, Gen.V m n ‖y i-y j‖ := by
      simp [f,Low.rp_mem,Low.triPoint_zero',pot]
    rw [← h₃,← tsum_mul_left,← sub_le_iff_le_add',← Low.tsum_notMem hs]
    exact Summable.tsum_le_tsum (fun q => h₁ _ _ q.2) (hs.subtype _)
      (((Low.summable_dcy ha hn _).subtype _).mul_left D)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₂ i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h₃
  rw [show ref ℓ 0 S = sites ℓ S by funext i; simp [ref,sites],Low.torus_eq hn hm hl hS,cost]
  refine sub_le_sub ?_ le_rfl
  change 1/2 * (∑ i, ∑' q, f i q) ≤ 1/2 * (∑ i, ∑ j, Gen.V m n ‖y i-y j‖) + D * bdS n a S
  have h₄ := mul_nonneg hD.le (Low.bdS_nonneg n a S)
  unfold bdS at *
  linarith only [h₃,h₄]

lemma periodic_insert (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hk : 0 < κ) (hk' : κ ≤ 1/200) (hb : 0 < β) (hD : 0 < D)
    (hc : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (hΓ : Γ.index ≠ 0) (hS : Reps Γ S) {Λ : Set Plane} (hΛ : TorusCell ℓ Γ Λ) :
    trial m n κ β ℓ a D ∅ S ≤ ee (Low.LZ Λ (torusEnergy m n ℓ Γ (ι := Fin Γ.index))
      (Γ.index * Gen.latEnergy m n ℓ) β) := by
  have hl : 0 < ℓ := by linarith
  let c := Γ.index * Gen.latEnergy m n ℓ
  have he := Low.torus_ens hn hm hl hΓ hS hΛ c
  have hΛ' : TorusCell ℓ Γ (Low.fundD ℓ S) :=
    ⟨Low.measurableSet_fundD _ _,Low.fundD_unique hl S hS⟩
  have hcard := Low.card_reps hS
  have hi := insert_trial hk hk' hl hb 0 (torusEnergy m n ℓ Γ) (S.card * Gen.latEnergy m n ℓ)
    (fun σ => Low.torus_comp _ σ) (Λ := Low.fundD ℓ S) (ae_of_all _ fun _ => id)
    (periodic_fit hl hk') (periodic_energy hn hm ha hal hk' hD hc hS)
  rw [ee,← he.lintegral_eq hb.le, Low.torus_int hΛ hΛ']
  have h₁ := Low.lint_equiv (Fintype.equivOfCardEq ((Fintype.card_coe S).trans
    (hcard.trans (Fintype.card_fin Γ.index).symm))) (Low.fundD ℓ S)
    (fun x : Fin Γ.index → Plane => ee (-β * (torusEnergy m n ℓ Γ x - c)))
  simp only [Low.torus_comp] at h₁
  rw [hcard] at hi
  exact hi.trans_eq (congrArg ((Γ.index.factorial:ℝ≥0∞)⁻¹ * ·) h₁.symm)

/-- Exact trial at `t = 1`. The bound includes self-images and holds even
for a nonreduced basis of the period lattice. -/
theorem periodic_trial_lower (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ α β₀ : ℝ, 0 < α ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α β → u ≤ max 1 (wPer m n b₁ b₂) →
      Real.exp (N * Comparison.siteFree m n χ κ β 1 - C*β*N * bn n u) ≤
        partition β (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂) := by
  let a := ell m n tp / 2
  have ha : 0 < a := half_pos (ell_pos hn hm (by linarith))
  have hl := Gen.spacing_pos hn hm
  have he : ell m n 1 = Gen.spacing m n := by simp [ell]
  have hal : 2*a ≤ Gen.spacing m n := by
    unfold a; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ell_le hn hm htp.le
  obtain ⟨k,η,C,D,hk,hk',hη,_,hC,hD,hcross,h⟩ := lattice_trial hn hm hχ htp
  obtain ⟨B,hB,hbd⟩ := exterior hn ha
  obtain ⟨K,hK,hr⟩ := short_reps hl
  refine ⟨k,C*(B*(1+2*K)+1),hk,by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨α,b,hα,hb,ht⟩ := h κ hκ hκ'
  refine ⟨α,b,hα,hb,?_⟩
  intro β hβ N hN b₁ b₂ hdet u hu hcap hw
  have hd : Low.dt b₁ b₂ ≠ 0 := by omega
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd).trans hdet
  have hΓ : Γ.index ≠ 0 := by omega
  clear hdet
  subst N
  obtain ⟨S,hS,hs⟩ := hr b₁ b₂ hΓ u hu hw
  have hc : S.card = Γ.index := Low.card_reps hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hβ' := zero_lt_one.trans_le (hb.trans hβ)
  have hΛ := per_cell hl hd
  have h₁ := ht β hβ 1 ⟨by linarith,htp.le⟩ false u hu hcap S hne ∅
  simp only [he,marked,Bool.false_eq_true,ite_false,mem_empty_iff_false,Finset.filter_false,
    Finset.card_empty,Nat.cast_zero,add_zero,hc] at h₁
  have h₂ := Pinned.ee_le (h₁.trans
    (periodic_insert hn hm ha hal hκ (hκ'.trans hk') hβ' hD hcross hΓ hS hΛ))
  have h₃ := hbd a le_rfl S (bdry S) (by positivity)
    (Nat.cast_le.mpr (exits_unit _ _ rfl)) (Nat.cast_le.mpr (exits_unit _ _ rfl)) u hu
  rw [hc] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*β*B*bn n u from
    mul_nonneg (by positivity) (bn_pos _ hu).le)
  have h₅ := Low.torus_ens hn hm hl hΓ hS hΛ (Γ.index*Gen.e m n)
  have hU : perE m n b₁ b₂ (N := Γ.index) = torusEnergy m n (Gen.spacing m n) Γ :=
    funext (perE_torus hn hm hd)
  have hlat : Gen.latEnergy m n (Gen.spacing m n) = eT m n 1 := by
    rw [← he]; exact latEnergy_ell hn hm one_pos
  rw [hU,← Real.le_log_iff_exp_le (h₅.partition_pos hβ'.le),Comparison.siteFree,he]
  rw [Low.LZ,hlat] at h₂
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₃ (mul_pos hC hβ').le]

end LJ.Exp.Finite.Exact
