import LJExp.Finite.Exact.Labels
import LJExp.Finite.Frozen
import LJExp.Comparison.Canonical

/-! # The canonical trial in an arbitrary frozen container -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site sites HF HB Ens LZ bdS dcy)
open LowStatement (partition)
open Pinned (ee ee_mono)

variable {S : Finset Site} {Λ : Set Plane} {κ β ℓ m n a D tp : ℝ} {χ : ℝ → ℝ}

def incomplete (ℓ : ℝ) (Λ : Set Plane) : Set Site :=
  {p | volume (Local.voronoi ℓ p \ Λ) ≠ 0}

lemma incomplete_count (ℓ : ℝ) (Λ : Set Plane) (S : Finset Site) :
    marked false (incomplete ℓ Λ) S = hLam ℓ S Λ := by
  let P := fun p => p ∈ incomplete ℓ Λ
  let e : {p : S // P p.1} → S.filter P := fun p => ⟨p.1,Finset.mem_filter.mpr ⟨p.1.2,p.2⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j h => Subtype.ext (Subtype.ext (congrArg (fun x : S.filter P => x.val) h)),?_⟩
    rintro ⟨p,hp⟩
    exact ⟨⟨⟨p,(Finset.mem_filter.mp hp).1⟩,(Finset.mem_filter.mp hp).2⟩,rfl⟩
  change ((S.filter P).card : ℝ) = Nat.card {p : S // P p.1}
  rw [Nat.card_eq_of_bijective e he,Nat.card_eq_fintype_card,Fintype.card_coe]

def enlarged (ℓ : ℝ) (Λ : Set Plane) :=
  {x | x ∈ Λ ∨ ∃ p ∉ incomplete ℓ Λ, x ∈ Local.voronoi ℓ p}

lemma enlarged_ae (ℓ : ℝ) (Λ : Set Plane) : ∀ᵐ x ∂volume, x ∈ enlarged ℓ Λ → x ∈ Λ := by
  have h (p : Site) : ∀ᵐ x ∂volume, p ∉ incomplete ℓ Λ → x ∈ Local.voronoi ℓ p → x ∈ Λ := by
    by_cases hp : p ∈ incomplete ℓ Λ
    · exact ae_of_all _ fun x hn => False.elim (hn hp)
    have h₀ : volume (Local.voronoi ℓ p \ Λ) = 0 := not_ne_iff.mp hp
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      by_contra hn
      exact hx fun _ he => by_contra fun h => hn ⟨he,h⟩) h₀
  filter_upwards [ae_all_iff.mpr h] with x hx h₁
  exact h₁.elim id (by rintro ⟨p,hp,he⟩; exact hx p hp he)

lemma nearest (hl : 0 < ℓ) (y : Plane) : ∃ p, y ∈ Local.voronoi ℓ p := by
  have h := Low.finite_sites_ball hl y ℓ hl.le
  obtain ⟨q,hq⟩ := Low.exists_near hl y
  have hne : h.toFinset.Nonempty := ⟨q,h.mem_toFinset.mpr (hq.trans (by linarith))⟩
  obtain ⟨p,hp,hmin⟩ := h.toFinset.exists_min_image (fun p => ‖y-triPoint ℓ p‖) hne
  refine ⟨p,fun r => ?_⟩
  by_cases hr : ‖y-triPoint ℓ r‖ ≤ ℓ
  · exact hmin r (h.mem_toFinset.mpr hr)
  exact (show ‖y-triPoint ℓ p‖ ≤ ℓ from h.mem_toFinset.mp hp).trans (not_le.mp hr).le

lemma frozen_fit (hl : 0 < ℓ) (hk : κ ≤ 1/200) (hΛ : Local.FrozenBox ℓ S Λ)
    (v : S → Plane) (hv : v ∈ safe κ ℓ (incomplete ℓ Λ) S) (i : S) :
    (ref ℓ 0 S + v) i ∈ enlarged ℓ Λ := by
  let y := triPoint ℓ i.val + v i
  rw [Pi.add_apply,ref,zero_add]
  by_cases hi : i.1 ∈ incomplete ℓ Λ
  · refine Or.inl (hΛ.1 _ i.2 (Metric.mem_ball.mpr ?_))
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith only [hv.2.2 i hi,mul_le_mul_of_nonneg_right hk hl.le,hl]
  obtain ⟨p,hp⟩ := nearest hl y
  refine Or.inr ⟨p,?_,hp⟩
  intro hbad
  have hne : i.val ≠ p := fun e => hi (e.symm ▸ hbad)
  have h₁ := (hv.2.1 i p (Or.inr ⟨hbad,hne⟩)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (triPoint ℓ i.val) y (triPoint ℓ p)
  have h₃ := hp i.val
  have he : ‖y-triPoint ℓ i.val‖ = ‖v i‖ := by unfold y; rw [add_sub_cancel_left]
  rw [norm_sub_rev _ y,he,← Low.triPoint_sub'] at h₂
  linarith only [h₁,h₂,h₃,he,Low.norm_triPoint_pos hl (sub_ne_zero.mpr hne),hl]

lemma frozen_energy (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hk : κ ≤ 1/200)
    (hc : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    {T : Set Site} (v : S → Plane) (hv : v ∈ safe κ ℓ T S) :
    HB m n ℓ S (ref ℓ 0 S + v) - S.card * Gen.latEnergy m n ℓ ≤ cost m n ℓ a D S v := by
  have hl : 0 < ℓ := by linarith
  have he : ref ℓ 0 S = sites ℓ S := by funext i; simp [ref,sites]
  rw [he,cost]
  refine sub_le_sub ?_ le_rfl
  change HF m n (sites ℓ S + v) + _ ≤ _
  refine add_le_add le_rfl ?_
  rw [bdS,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p : {p : Site // p ∉ S} => hc i.val p.val
    (fun e => p.2 (e ▸ i.2)) _ ?_)
    ((Low.summable_V hn hm hl _).subtype _) (((Low.summable_dcy ha hn _).subtype _).mul_left D)
  have h₁ := (hv.2.1 i p.val (Or.inl p.2)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h₂ : 2 * ‖triPoint a (i.1-p.val)‖ ≤ ‖triPoint ℓ (i.1-p.val)‖ := by
    rw [Gen.triPoint_one_norm _ ha,Gen.triPoint_one_norm _ hl,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hal (norm_nonneg _)
  have h₃ := norm_sub_le ((sites ℓ S + v) i - triPoint ℓ p.val) (v i)
  rw [show (sites ℓ S + v) i - triPoint ℓ p.val - v i = triPoint ℓ (i.val-p.val)
    by rw [Low.triPoint_sub']; simp only [Pi.add_apply,sites]; abel] at h₃
  linarith [norm_nonneg (v i)]

lemma shift_ref {Λ : Set Plane} {N : ℕ} {U : (Fin N → Plane) → ℝ} {x : ℝ}
    (h : Ens Λ U x) (y : ℝ) : Ens Λ U y := by
  obtain ⟨K,hK⟩ := h.lb
  refine ⟨h.meas,h.fin,h.pos,h.mU,y-x+K,?_⟩
  filter_upwards [hK] with v hv
  linarith

lemma frozen_insert (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hk : 0 < κ) (hk' : κ ≤ 1/200) (hb : 0 < β)
    (hc : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (hle : ℓ ≤ Gen.spacing m n) (hS : S.Nonempty) (hΛm : MeasurableSet Λ)
    (hΛ : Local.FrozenBox ℓ S Λ) :
    trial m n κ β ℓ a D (incomplete ℓ Λ) S ≤
      ee (LZ Λ (frozenE m n ℓ S (N := S.card)) (S.card * Gen.latEnergy m n ℓ) β) := by
  have hl : 0 < ℓ := by linarith
  let r := S.card * Gen.latEnergy m n ℓ
  have he := shift_ref (frozen_ensemble hn hm hl hle hS hΛm hΛ).1 r
  have hu : frozenE m n ℓ S (N := S.card) = HB m n ℓ S := by
    funext x; rw [frozenE,← Low.HF_energy hn hm]; rfl
  rw [hu,ee,← he.lintegral_eq hb.le]
  have h₁ := insert_trial hk hk' hl hb 0 (HB m n ℓ S) r (fun σ => Low.HB_comp _ _ _ _ σ)
    (enlarged_ae ℓ Λ) (frozen_fit hl hk' hΛ) (frozen_energy hn hm ha hal hk' hc)
  refine h₁.trans_eq ?_
  have h₂ := Low.lint_equiv S.equivFin Λ (fun x => ee (-β * (HB m n ℓ S x - r)))
  simp only [Low.HB_comp] at h₂
  exact congrArg ((S.card.factorial:ℝ≥0∞)⁻¹ * ·) h₂.symm

def error (short : Bool) (n u ℓ : ℝ) (S : Finset Site) (Λ : Set Plane) :=
  bn n u + u^2 * bdry S / S.card + (if short then 0 else (hLam ℓ S Λ:ℝ) / S.card)

/-- Both frozen trial bounds, with exactly the site free energy used in
the fixed-number comparison. The shorter scale allows arbitrary clipping. -/
theorem frozen_trial_lower (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ α β₀ : ℝ, 0 < α ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ t ∈ Icc 1 tp, ∀ S : Finset Site, S.Nonempty →
    ∀ Λ : Set Plane, MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ short : Bool, ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
      let ℓ := ell m n t
      Real.exp (S.card * Comparison.siteFree m n χ κ β t -
        C*β*S.card * error short n u ℓ S Λ) ≤ partition β Λ (N := S.card) (frozenE m n ℓ S) := by
  let a := ell m n tp / 2
  have ha : 0 < a := half_pos (ell_pos hn hm (by linarith))
  obtain ⟨k,η,C,D,hk,hk',he,_,hC,_,hcross,h⟩ := lattice_trial hn hm hχ htp
  obtain ⟨B,hB,hbd⟩ := frozen_exterior hn ha
  refine ⟨k,C*(B+1),hk,by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨α,b,hα,hb,ht⟩ := h κ hκ hκ'
  refine ⟨α,b,hα,hb,?_⟩
  intro β hβ t htr S hS Λ hΛm hΛ short u hu hu' ℓ
  have hβ' := zero_lt_one.trans_le (hb.trans hβ)
  have ht₀ := zero_lt_one.trans_le htr.1
  have hal : 2*a ≤ ℓ := by
    unfold a; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Vibration.ell_lower hn hm ht₀ htr.2
  have h₁ := Pinned.ee_le ((ht β hβ t ⟨by linarith [htr.1],htr.2⟩ short u hu hu' S hS
    (incomplete ℓ Λ)).trans (frozen_insert hn hm ha hal hκ (hκ'.trans hk') hβ'
      hcross (ell_le hn hm htr.1) hS hΛm hΛ))
  have h₂ := (frozen_ensemble hn hm (by linarith : 0 < ℓ) (ell_le hn hm htr.1) hS hΛm hΛ).1
  have hpos : 0 < partition β Λ (N := S.card) (frozenE m n ℓ S) := by
    rw [show frozenE m n ℓ S (N := S.card) = HB m n ℓ S by
      funext x; rw [frozenE,← Low.HF_energy hn hm]; rfl]
    exact h₂.partition_pos hβ'.le
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have heq : (S.card:ℝ) * error short n u ℓ S Λ =
      S.card * bn n u + u^2 * bdry S + marked short (incomplete ℓ Λ) S := by
    unfold error
    rw [mul_add,mul_add,mul_div_cancel₀ _ hN.ne']
    cases short
    · rw [incomplete_count]; simp [mul_div_cancel₀ _ hN.ne']
    · simp [marked]
  have hx := hbd a le_rfl S u hu
  have hw : 0 ≤ marked short (incomplete ℓ Λ) S := by unfold marked; split <;> positivity
  rw [← Real.le_log_iff_exp_le hpos, mul_assoc _ (S.card:ℝ),heq,Comparison.siteFree]
  rw [LZ,latEnergy_ell hn hm ht₀] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hx (mul_pos hC hβ').le,
    mul_nonneg (mul_pos (mul_pos hC hB) hβ').le hw,
    show 0 ≤ C*β*u^2*bdry S by positivity]

end LJ.Exp.Finite.Exact
