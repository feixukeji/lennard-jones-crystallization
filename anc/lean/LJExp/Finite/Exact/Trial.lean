import LJExp.Finite.Exact.Grid

/-! # A trial with all prescribed sites, without a size restriction -/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site HF sites bdS dcy)
open Pinned (ee ee_mono)

variable {S : Finset Site} {T : Set Site} {short : Bool}
  {m n κ ℓ β t tp a u s D C F : ℝ} {χ : ℝ → ℝ}

lemma ee_add (x y : ℝ) : ee (x+y) = ee x * ee y := by
  rw [ee,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

private lemma transfer {N : ℕ} (e : Fin N ≃ S) (hk : 0 < κ) (hl : 0 < ℓ)
    (ht : ∀ p ∈ S, ∀ q ∈ S, blocks short T u s p = blocks short T u s q)
    (v : S → Plane) (hv : v ∘ e ∈ moves short κ ℓ (Subtype.val ∘ e)) :
    v ∈ safe κ ℓ T S := by
  have hm (i : S) (q : Site) (hq : q ∉ S) : ‖v i‖ ≤ κ * ‖triPoint ℓ (i.1-q)‖ := by
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [← neg_sub q,Local.triPoint_neg,norm_neg]
    exact hv.2.1 i q (by rintro ⟨j,rfl⟩; exact hq (e j).2)
  have hs (i : S) (h : i.1 ∈ T) : ‖v i‖ ≤ κ*ℓ := by
    cases short
    · let q : Site := i.1 + (1,0)
      have hq : q ∉ S := by
        intro hq
        have he := congrArg Prod.snd (ht _ i.2 _ hq)
        by_cases h' : q ∈ T
        · simp [blocks,h,h',q] at he
        · simp [blocks,h,h'] at he
      have he : ‖triPoint ℓ (i.1-q)‖ = ℓ := by
        rw [Gen.triPoint_one_norm _ hl, norm_unit _ (by simp [q]),mul_one]
      exact (hm i q hq).trans_eq (by rw [he])
    · obtain ⟨i,rfl⟩ := e.surjective i
      exact (hv.2.2 rfl i).trans (by nlinarith)
  refine ⟨?_,?_,hs⟩
  · intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact (hv.1 i j).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro i q (hq|⟨hq,hne⟩)
    · exact hm i q hq
    by_cases h : q ∈ S
    · have hi : short = true ∨ i.1 ∈ T := by
        by_contra! hn
        have he := congrArg Prod.snd (ht _ i.2 _ h)
        simp [blocks,hn.1,hn.2,hq] at he
      have h₁ : ‖v i‖ ≤ κ*ℓ := by
        rcases hi with h'|h'
        · obtain ⟨j,rfl⟩ := e.surjective i
          exact (hv.2.2 h' j).trans (by nlinarith)
        exact hs i h'
      exact h₁.trans (mul_le_mul_of_nonneg_left (Low.norm_triPoint_pos hl (sub_ne_zero.mpr hne)) hk.le)
    exact hm i q h

private lemma one_block {N : ℕ} (e : Fin N ≃ S) (hk : 0 < κ) (hl : 0 < ℓ) (hb : 0 < β)
    (ht : ∀ p ∈ S, ∀ q ∈ S, blocks short T u s p = blocks short T u s q)
    (hE : HF m n (sites ℓ S) ≤ S.card * Gen.latEnergy m n ℓ + C * bdS n a S)
    (D : ℝ) :
    ee (-β*((C+D)*bdS n a S)) * integralPiece short m n κ β ℓ (Subtype.val ∘ e) ≤
      trial m n κ β ℓ a D T S := by
  let z := Subtype.val ∘ e
  let f := (moves short κ ℓ z).indicator (physical m n β ℓ z)
  have h₁ : integralPiece short m n κ β ℓ z = ∫⁻ v : S → Plane, f (v ∘ e) := by
    rw [integralPiece,← lintegral_indicator (moves_measurable _ _ _ _),
      ← Pinned.pull_integral e.symm (LinearIsometryEquiv.refl ℝ Plane)]
    rfl
  rw [h₁,trial,← lintegral_indicator (safe_measurable _ _ _ _),← lintegral_const_mul' _ _
    (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun v => ?_
  unfold f
  by_cases hv : v ∘ e ∈ moves short κ ℓ z
  · rw [indicator_of_mem hv,indicator_of_mem (transfer e hk hl ht v hv),physical,← ee_add]
    have he : (triPoint ℓ ∘ z) + v ∘ e = (sites ℓ S + v) ∘ e := rfl
    rw [he,Low.HF_comp,show triPoint ℓ ∘ z = sites ℓ S ∘ e from rfl,Low.HF_comp]
    refine ee_mono ?_
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left hE hb.le]
  rw [indicator_of_notMem hv,mul_zero]; exact zero_le

private lemma join_blocks (hn : 2 < n) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hκ : κ ≤ 1/100) (hβ : 0 < β) (hD : 0 < D)
    (hb : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (short : Bool) (T : Set Site) (u s F C : ℝ)
    (hone : ∀ S : Finset Site, S.Nonempty →
      (∀ p ∈ S, ∀ q ∈ S, blocks short T u s p = blocks short T u s q) →
      ee (S.card*F - C*bdS n a S) ≤ trial m n κ β ℓ a D T S)
    (S : Finset Site) (hS : S.Nonempty) :
    ee (S.card*F - C*(bdS n a S + separated (blocks short T u s) n a S)) ≤
      trial m n κ β ℓ a D T S := by
  let f := blocks short T u s
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ p ∈ S, ∀ q ∈ S, f p = f q
    · have he : separated f n a S = 0 := Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ite_eq_left (h _ i.2 _ j.2)
      rw [show separated (blocks short T u s) n a S = 0 from he,add_zero]
      exact hone S hS h
    push Not at h
    obtain ⟨p,hp,q,hq,hne⟩ := h
    let U := S.filter (fun i => f i = f p)
    let V := S.filter (fun i => ¬f i = f p)
    have hu : p ∈ U := Finset.mem_filter.mpr ⟨hp,rfl⟩
    have hv : q ∈ V := Finset.mem_filter.mpr ⟨hq,Ne.symm hne⟩
    have he : S = U ∪ V := (Finset.filter_union_filter_not_eq _ _).symm
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hu' : U ⊂ S := ⟨Finset.filter_subset _ _,fun h => Finset.disjoint_left.mp hd (h hq) hv⟩
    have hv' : V ⊂ S := ⟨Finset.filter_subset _ _,fun h => Finset.disjoint_left.mp hd hu (h hp)⟩
    have hf : ∀ i ∈ U, ∀ j ∈ V, f i ≠ f j := fun i hi j hj e =>
      (Finset.mem_filter.mp hj).2 (e.symm.trans (Finset.mem_filter.mp hi).2)
    have hc : (S.card:ℝ) = U.card + (V.card:ℝ) := by rw [he,Finset.card_union_of_disjoint hd,Nat.cast_add]
    refine le_trans ?_ (trial_join hn ha hal hκ hβ hD hb T he hd)
    refine le_trans ?_ (mul_le_mul' (ih U hu' ⟨p,hu⟩) (ih V hv' ⟨q,hv⟩))
    rw [← ee_add, separated_split (blocks short T u s) hn ha he hd hf,hc]
    exact le_of_eq (congrArg ee (by ring))

/-- The integral uses physical displacements, with every mobile particle
present. `D * bdS` in `cost` pays also for a frozen exterior. -/
theorem lattice_trial (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    let a := ell m n tp / 2
    ∃ κ₀ η₀ C D : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1/200 ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧ 0 < D ∧
    (∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q)) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ α β₀ : ℝ, 0 < α ∧ 1 ≤ β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ t ∈ Icc (1-η₀) tp, ∀ short : Bool,
    ∀ u : ℝ, 1 ≤ u → u ≤ cap α (power short β) →
    ∀ S : Finset Site, S.Nonempty → ∀ T : Set Site,
      let ℓ := ell m n t
      ee (S.card * (fBeta m n χ κ β ℓ - Real.log β) -
        C*β*(bdS n a S + S.card * bn n u + marked short T S)) ≤
        trial m n κ β ℓ a D T S := by
  intro a
  have ha : 0 < a := half_pos (ell_pos hn hm (by linarith))
  obtain ⟨D,hD,hcross⟩ := cross_bound hn hm ha
  obtain ⟨k,η,B,hk,-,he,he',hB,h⟩ := trial_piece hn hm hχ htp
  obtain ⟨E,hE,hedge⟩ := edges_le hn ha
  obtain ⟨G,hG,hgrid⟩ := grid_partition hn ha
  obtain ⟨K,hK,hcr⟩ := Low.HF_crystal_le hn hm ha
  let L := K+D+B*E
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min k (1/200),η,B+L*(1+G),D,by positivity,min_le_right _ _,he,he',
    by positivity,hD,hcross,?_⟩
  intro κ hκ hκ'
  obtain ⟨α,hα,hα'⟩ := h κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨β₀,hb₀,hpiece⟩ := hα' 2 (by norm_num)
  refine ⟨α,β₀,hα,hb₀,?_⟩
  intro β hβ t ht short u hu hu' S hS T ℓ
  have hb := hb₀.trans hβ
  have hb' := zero_lt_one.trans_le hb
  have hal : 2*a ≤ ℓ := by
    unfold a
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Vibration.ell_lower hn hm (by linarith [ht.1]) ht.2
  have hl : 0 < ℓ := by linarith
  obtain ⟨s,hs⟩ := hgrid u hu S short T
  let F := fBeta m n χ κ β ℓ - Real.log β
  have hone (U : Finset Site) (hU : U.Nonempty)
      (ht' : ∀ p ∈ U, ∀ q ∈ U, blocks short T u s p = blocks short T u s q) :
      ee (U.card*(F-B/u) - L*β*bdS n a U) ≤ trial m n κ β ℓ a D T U := by
    have h₁ := hpiece β hβ t ht short u hu hu' U hU
      (fun p hp q hq => same_grid hu (congrArg Prod.fst (ht' p hp q hq))) U.equivFin.symm
    have h₂ : HF m n (sites ℓ U) ≤ U.card * Gen.latEnergy m n ℓ + K * bdS n a U := by
      have h₀ := hcr U 0 ℓ (by linarith)
      simp only [zero_add] at h₀
      exact h₀
    refine le_trans ?_ (one_block (a := a) U.equivFin.symm hκ hl hb' ht' h₂ D)
    refine le_trans ?_ (mul_le_mul_right h₁ _)
    rw [← ee_add]
    apply ee_mono
    unfold L F
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (hedge U) (mul_pos hB hb').le]
  have hκ₁ : κ ≤ 1/100 := (hκ'.trans (min_le_right _ _)).trans (by norm_num)
  refine (ee_mono ?_).trans (join_blocks hn ha hal hκ₁ hb' hD hcross short T u s
    (F-B/u) (L*β) hone S hS)
  have hcost : 0 ≤ marked short T S := by unfold marked; split <;> positivity
  have h₁ := Low.bdS_nonneg n a S
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (bn_pos n hu).le
  have h₃ : S.card * (B/u) ≤ B*β*(S.card * bn n u) := by
    have h₄ := (inv_le_bn n hu).trans (le_mul_of_one_le_left (bn_pos n hu).le hb)
    rw [show B/u = B*(1/u) by ring]
    linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ B*S.card by positivity)]
  unfold F
  linarith only [h₃,mul_le_mul_of_nonneg_left hs (mul_pos hL hb').le,
    mul_nonneg (mul_pos hB hb').le (add_nonneg h₁ hcost),
    mul_nonneg (mul_pos hL hb').le (add_nonneg (mul_nonneg hG.le h₁) (add_nonneg h₂ hcost))]

end LJ.Exp.Finite.Exact
