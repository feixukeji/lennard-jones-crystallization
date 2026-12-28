import LJExp.Finite.Main
import LJLocal.VolFlat
import LJLocal.VolPer

/-!
# Location orders at general exponents

The numerical constants in `VolSetup` are fixed. Multiplying the excess
by a constant depending on the exponents makes both its hypotheses hold.
Only the bonds actually used by an order have to be estimated. They form
a finite set of ordered pairs, also for an infinite completion.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.Finite

open Local (Lab Lb OL Vd pts bL pos kap1 K1c Hexagonal)
open Low (Site SPair IsCfg HexS)

variable {N : ℕ} {m n a c δ : ℝ} {Γ : AddSubgroup Plane} {F : Set Plane}
  {x : Fin N → Plane}

noncomputable def physical (a : ℝ) (z : Plane) := (a / aLJ) • z

lemma physical_inj (ha : 0 < a) : Function.Injective (physical a) :=
  smul_right_injective Plane (div_pos ha aLJ_pos).ne'

lemma physical_sq (ha : 0 < a) (z z' : Plane) :
    ‖physical a z - physical a z'‖ ^ 2 / a ^ 2 = Local.sq z z' := by
  have ha' := aLJ_pos
  rw [physical, physical, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold Local.sq
  field_simp

lemma physical_resc (ha : 0 < a) {κ : Type} (y : κ → Plane) (i : κ) :
    physical a (Gen.resc a y i) = y i := by
  have ha' := aLJ_pos
  rw [physical, Gen.resc, smul_smul, show a / aLJ * (aLJ / a) = 1 by field_simp, one_smul]

lemma resc_physical (ha : 0 < a) {κ : Type} (y : κ → Plane) :
    Gen.resc a (physical a ∘ y) = y := by
  funext i
  apply physical_inj ha
  exact physical_resc ha _ i

def nearLabel (Γ : AddSubgroup Plane) (F : Set Plane) (x : Fin N → Plane)
    (p : Fin N) (q : Lb N) : Prop :=
  q ∈ Lab Γ F ∧ |Local.sq (x p) (pos x q) - 1| ≤ 1 / 50

noncomputable def orderCost (x : Fin N → Plane) (L : OL N) : ℝ :=
  (L.map fun e => (e.2.map fun q => (Local.sq (x e.1) (pos x q) - 1) ^ 2).sum).sum

def centralPair (X Y : Set Plane) (q : Plane × Plane) : Prop :=
  q.1 ∈ X ∧ q.2 ∈ Y ∧ q.1 ≠ q.2

lemma order_pairs (P : SPair m n a) (ha : 0 < a)
    (hq : ∀ z : Plane, |‖z‖ ^ 2 / a ^ 2 - 1| ≤ 1 / 50 →
      c * (‖z‖ ^ 2 / a ^ 2 - 1) ^ 2 ≤ P.w z)
    (hx : Function.Injective (pts Γ F x)) {L : OL N}
    (hL : Vd (nearLabel Γ F x) (fun _ _ => True) L) :
    ∃ T : Finset (Plane × Plane),
      (∀ q ∈ T, centralPair (range (physical a ∘ x)) (range (physical a ∘ pts Γ F x)) q ∧
        ∃ i ∈ Local.plc L, physical a (x i) = q.1) ∧
      c * orderCost x L ≤ ∑ q ∈ T, P.w (q.1 - q.2) := by
  classical
  have hi : Function.Injective (physical a ∘ x) := by
    refine (physical_inj ha).comp (fun i j e => ?_)
    have h : bL Γ F i = bL Γ F j := hx (by rw [Local.pts_bL, Local.pts_bL]; exact e)
    have h' : Local.bs i = Local.bs j := congrArg Subtype.val h
    exact Option.some_injective _ (Prod.mk.inj h').1
  induction hL with
  | nil => exact ⟨∅, by simp, by simp [orderCost]⟩
  | @snoc L p A _ hp _ hg ih =>
    obtain ⟨T, hT, hTc⟩ := ih
    let f := fun q => (physical a (x p), physical a (pos x q))
    have hf : Set.InjOn f (A.toFinset : Set (Lb N)) := by
      intro q hq q' hq' e
      have h₁ := (hg.bond q (List.mem_toFinset.mp hq)).1
      have h₂ := (hg.bond q' (List.mem_toFinset.mp hq')).1
      have eq : (⟨q, h₁⟩ : ↥(Lab Γ F : Set (Lb N))) = ⟨q', h₂⟩ :=
        hx (physical_inj ha (congrArg Prod.snd e))
      exact congrArg Subtype.val eq
    have hd : Disjoint T (A.toFinset.image f) := by
      refine Finset.disjoint_left.mpr fun q hq hq' => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨i, hi', e⟩ := (hT _ hq).2
      exact hp ((show i = p from hi e) ▸ hi')
    refine ⟨T ∪ A.toFinset.image f, ?_, ?_⟩
    · intro q hq
      rw [Local.plc_append]
      rcases Finset.mem_union.mp hq with h | h
      · obtain ⟨h₁, i, hi', e⟩ := hT _ h
        exact ⟨h₁, i, List.mem_append_left _ hi', e⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hj', hdist⟩ := hg.bond j (List.mem_toFinset.mp hj)
      refine ⟨⟨⟨p, rfl⟩, ⟨⟨_, hj'⟩, rfl⟩, ?_⟩, p, by simp, rfl⟩
      change physical a (x p) ≠ physical a (pos x j)
      intro e
      rw [Local.sq, physical_inj ha e, sub_self, norm_zero] at hdist
      norm_num at hdist
    · rw [Finset.sum_union hd, Finset.sum_image hf]
      have he : orderCost x (L ++ [(p, A)]) = orderCost x L +
          (A.map fun q => (Local.sq (x p) (pos x q) - 1) ^ 2).sum := by simp [orderCost]
      rw [he, mul_add]
      refine add_le_add hTc ?_
      rw [← List.sum_toFinset _ hg.nodup, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq' => ?_
      have h := hq (physical a (x p) - physical a (pos x q))
      rw [physical_sq ha] at h
      exact h (hg.bond q (List.mem_toFinset.mp hq')).2

lemma cfg_pairs {P : SPair m n a} {Y : Set Plane} (h : IsCfg P c Y δ)
    (T : Finset (Plane × Plane)) (hT : ∀ q ∈ T, centralPair Y Y q) :
    ∑ q ∈ T, P.w (q.1 - q.2) ≤ 2 * δ := by
  obtain ⟨G, -, hG, h0, hs, hc, -⟩ := Low.exists_sqrt P.K P.kpos one_pos
  obtain ⟨Z, -, -, -, hk⟩ := h.k1 G (G.rapid hs hc) hG h0
  exact (le_add_of_nonneg_right (show 0 ≤ ∫ x, Z x ^ 2 from
    integral_nonneg fun _ => sq_nonneg _)).trans (hk T hT)

open Classical in
/-- The inequalities are expressed in the units of `VolSetup`, at spacing `aLJ`. -/
structure VolBounds (Γ : AddSubgroup Plane) (F : Set Plane) (x : Fin N → Plane) (d : ℝ) : Prop where
  bonds : ∀ L : OL N, Vd (nearLabel Γ F x) (fun _ _ => True) L → kap1 * orderCost x L ≤ d
  bad : ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (pts Γ F x)
    (bL Γ F i)).card : ℝ) ≤ K1c * d

lemma bounds_of_pairs (P : SPair m n a) (ha : 0 < a) {b A : ℝ}
    (hc : 0 < c) (hA : 2 * kap1 / c ≤ A) (hb : b ≤ K1c * A) (hd : 0 ≤ δ)
    (hq : ∀ z : Plane, |‖z‖ ^ 2 / a ^ 2 - 1| ≤ 1 / 50 →
      c * (‖z‖ ^ 2 / a ^ 2 - 1) ^ 2 ≤ P.w z)
    (hx : Function.Injective (pts Γ F x))
    (hpair : ∀ T : Finset (Plane × Plane), (∀ q ∈ T, centralPair
      (range (physical a ∘ x)) (range (physical a ∘ pts Γ F x)) q) →
      ∑ q ∈ T, P.w (q.1 - q.2) ≤ 2 * δ)
    (hbad : ∀ T : Finset Plane, (∀ p ∈ T, p ∈ range (physical a ∘ x) ∧
      ¬ HexS a (1 / 50) (range (physical a ∘ pts Γ F x)) p) → (T.card : ℝ) ≤ b * δ) :
    VolBounds Γ F x (A * δ) := by
  classical
  constructor
  · intro L hL
    obtain ⟨T, hT, h⟩ := order_pairs P ha hq hx hL
    have h1 := h.trans (hpair T fun q hq' => (hT q hq').1)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ kap1 by unfold kap1; norm_num)
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hA) hd
    exact le_of_mul_le_mul_left (by linarith) hc
  · let T := Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (pts Γ F x) (bL Γ F i)
    have hi : Function.Injective (physical a ∘ x) := by
      refine (physical_inj ha).comp (fun i j e => ?_)
      have h : bL Γ F i = bL Γ F j := hx (by rw [Local.pts_bL, Local.pts_bL]; exact e)
      have h' : Local.bs i = Local.bs j := congrArg Subtype.val h
      exact Option.some_injective _ (Prod.mk.inj h').1
    have h1 := hbad (T.image (physical a ∘ x)) (by
      intro p hp
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hp
      refine ⟨mem_range_self i, fun hh => (Finset.mem_filter.mp hi').2 ?_⟩
      have ht := labelled_hex ha ((physical_inj ha).comp hx) (i := bL Γ F i)
        (τ := 1 / 50) (by rw [Function.comp_apply, Local.pts_bL]; exact hh)
      rwa [resc_physical ha] at ht)
    rw [Finset.card_image_of_injective _ hi] at h1
    rw [← mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right hb hd)

theorem bounds_of_cfg {P : SPair m n a} (ha : 0 < a) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {Γ : AddSubgroup Plane} {F : Set Plane}
    {x : Fin N → Plane} {d : ℝ}, Function.Injective (pts Γ F x) →
    IsCfg P c (range (physical a ∘ pts Γ F x)) d → VolBounds Γ F x (A * d) := by
  obtain ⟨b, hb, hq⟩ := P.quad
  have h1 : 0 < K1c := by unfold K1c; norm_num
  have h2 : 0 < kap1 := by unfold kap1; norm_num
  let A := max (2 * kap1 / b) (c⁻¹ / K1c)
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro N Γ F x d hx h
  have hsub : range (physical a ∘ x) ⊆ range (physical a ∘ pts Γ F x) := by
    rintro _ ⟨i, rfl⟩; exact ⟨bL Γ F i, by rw [Function.comp_apply, Local.pts_bL]; rfl⟩
  refine bounds_of_pairs P ha (b := c⁻¹) hb (le_max_left _ _) ?_ h.nonneg hq hx
    (fun T hT => cfg_pairs h T (fun p hp => ⟨hsub (hT p hp).1, (hT p hp).2⟩)) ?_
  · rw [mul_comm, ← div_le_iff₀ h1]; exact le_max_right _ _
  intro T hT
  rw [← mul_le_mul_iff_right₀ hc, mul_inv_cancel_left₀ hc.ne']
  exact h.k2 T fun p hp => ⟨hsub (hT p hp).1, (hT p hp).2⟩

end LJ.Exp.Finite
