import LJExp.Six.Basic

/-! # Measurability of the sixfold field

Quantify over particles with the counting kernel. In particular there is
no measurability requirement on an enumeration chosen by classical choice.
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {α : Type*} [MeasurableSpace α]

lemma all_set {ι : Type*} [Countable ι] {p : α → ι → Prop}
    (h : ∀ i, MeasurableSet {a | p a i}) : MeasurableSet {a | ∀ i, p a i} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter h

lemma some_set {ι : Type*} [Countable ι] {p : α → ι → Prop}
    (h : ∀ i, MeasurableSet {a | p a i}) : MeasurableSet {a | ∃ i, p a i} := by
  simpa only [ofPred_exists] using MeasurableSet.iUnion h

lemma exists_pt {c : α → Config} (hc : Measurable c) {p : α → Plane → Prop}
    (hp : MeasurableSet {z : α × Plane | p z.1 z.2}) :
    MeasurableSet {a | ∃ x ∈ (c a).1, p a x} := by
  have h := Config.measurable_meas_set hc (B := fun a => {x | p a x}) hp
  simpa only [preimage, mem_compl_iff, mem_singleton_iff, ← ne_eq,
    Config.meas_ne_zero_iff, mem_ofPred_eq] using h (measurableSet_singleton 0).compl

lemma all_pt {c : α → Config} (hc : Measurable c) {p : α → Plane → Prop}
    (hp : MeasurableSet {z : α × Plane | p z.1 z.2}) :
    MeasurableSet {a | ∀ x ∈ (c a).1, p a x} := by
  have h := (exists_pt hc (p := fun a x => ¬p a x) hp.compl).compl
  simpa only [compl_ofPred, not_exists, not_and, not_not] using h

lemma exists_pts {n : ℕ} {c : α → Config} (hc : Measurable c)
    {p : α → (Fin n → Plane) → Prop}
    (hp : MeasurableSet {z : α × (Fin n → Plane) | p z.1 z.2}) :
    MeasurableSet {a | ∃ v, (∀ i, v i ∈ (c a).1) ∧ p a v} := by
  induction n generalizing α with
  | zero =>
    have e : {a | ∃ v, (∀ i, v i ∈ (c a).1) ∧ p a v} = {a | p a 0} := by
      ext a
      constructor
      · rintro ⟨v, _, h⟩
        rw [Subsingleton.elim v 0] at h
        exact h
      · exact fun h => ⟨0, fun i => Fin.elim0 i, h⟩
    rw [e]
    exact (measurable_id.prodMk (measurable_const (a := (0 : Fin 0 → Plane)))) hp
  | succ n ih =>
    let F : (α × Plane) × (Fin n → Plane) → α × (Fin (n+1) → Plane) :=
      fun z => (z.1.1, Fin.cons z.1.2 z.2)
    have hm : Measurable F := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr ?_)
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_snd.comp measurable_fst
      | succ i => exact (measurable_pi_apply i).comp measurable_snd
    have h := ih (hc.comp measurable_fst)
      (p := fun a v => p a.1 (Fin.cons a.2 v)) (hm hp)
    have e : {a | ∃ v, (∀ i, v i ∈ (c a).1) ∧ p a v} =
        {a | ∃ x ∈ (c a).1, ∃ v, (∀ i, v i ∈ (c a).1) ∧ p a (Fin.cons x v)} := by
      ext a
      constructor
      · rintro ⟨v, hv, h'⟩
        exact ⟨v 0, hv 0, Fin.tail v, fun i => hv i.succ, by simpa⟩
      · rintro ⟨x, hx, v, hv, h'⟩
        exact ⟨Fin.cons x v, Fin.forall_fin_succ.mpr ⟨hx, hv⟩, h'⟩
    rw [e]
    exact exists_pt hc h

variable {c : α → Config} {x z : α → Plane} {ℓ q : ℝ}

lemma measurable_closest (hc : Measurable c) (hz : Measurable z) (hx : Measurable x) :
    MeasurableSet {a | IsClosest ℓ (c a).1 (z a) (x a)} := by
  refine ((hc.prodMk hx) measurableSet_mem).inter
    ((measurableSet_le (hx.sub hz).norm measurable_const).inter ?_)
  apply all_pt hc
  have hx' : Measurable fun p : α × Plane => x p.1 := hx.comp measurable_fst
  have hy : Measurable fun p : α × Plane => p.2 := measurable_snd
  have hz' : Measurable fun p : α × Plane => z p.1 := hz.comp measurable_fst
  have h1 := (hx'.sub hz').norm
  have h2 := (hy.sub hz').norm
  exact (measurableSet_lt h1 h2).union ((measurableSet_eq_fun h1 h2).inter
    ((measurableSet_lt ((Low.measurable_coord 0).comp hx') ((Low.measurable_coord 0).comp hy)).union
      ((measurableSet_eq_fun ((Low.measurable_coord 0).comp hx') ((Low.measurable_coord 0).comp hy)).inter
        (measurableSet_le ((Low.measurable_coord 1).comp hx') ((Low.measurable_coord 1).comp hy)))))

def fan (ℓ q : ℝ) (T : Config) (x : Plane) (v : Fin 6 → Plane) : Prop :=
  Function.Injective v ∧ range v = nbrs ℓ T.1 x ∧
  (∀ k, |‖v k - x‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) ∧
  (∀ k, |‖v (k + 1) - v k‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) ∧
  ∀ k, 0 < Local.cross (v k - x) (v (k + 1) - x)

lemma fan_meas (hc : Measurable c) (hx : Measurable x) {v : α → Fin 6 → Plane}
    (hv : Measurable v) : MeasurableSet {a | fan ℓ q (c a) (x a) (v a)} := by
  have hm (k) := (measurable_pi_apply k).comp hv
  have hi : MeasurableSet {a | Function.Injective (v a)} := by
    change MeasurableSet {a | ∀ i j, v a i = v a j → i = j}
    apply all_set; intro i; apply all_set; intro j
    by_cases h : i = j
    · simp [h]
    · simp only [h, imp_false]
      exact (measurableSet_eq_fun (hm i) (hm j)).compl
  have hr : MeasurableSet {a | range (v a) = nbrs ℓ (c a).1 (x a)} := by
    simp only [Set.Subset.antisymm_iff, Set.range_subset_iff]
    apply MeasurableSet.inter
    · apply all_set
      intro i
      exact ((hc.prodMk (hm i)) measurableSet_mem).inter
        ((measurableSet_eq_fun (hm i) hx).compl.inter
          (measurableSet_le ((hm i).sub hx).norm measurable_const))
    · have h : MeasurableSet {a | ∀ y ∈ (c a).1, ¬(y ≠ x a ∧ ‖y - x a‖ ≤ 13 / 10 * ℓ) ∨
          ∃ i, v a i = y} := by
        apply all_pt hc
        have h1 : Measurable fun p : α × Plane => x p.1 := hx.comp measurable_fst
        refine ((measurableSet_eq_fun measurable_snd h1).compl.inter
          (measurableSet_le (measurable_snd.sub h1).norm measurable_const)).compl.union ?_
        exact some_set fun i => measurableSet_eq_fun ((hm i).comp measurable_fst) measurable_snd
      simp only [← imp_iff_not_or, and_imp] at h
      simp only [nbrs, mem_ofPred_eq, and_imp, Set.mem_range]
      exact h
  have cm : Continuous (fun p : Plane × Plane => Local.cross p.1 p.2) := by
    unfold Local.cross; fun_prop
  refine hi.inter (hr.inter (MeasurableSet.inter (all_set fun k => ?_)
    (MeasurableSet.inter (all_set fun k => ?_) (all_set fun k => ?_))))
  · exact measurableSet_le (((((hm k).sub hx).norm.pow_const 2).div_const _).sub_const _).norm
      measurable_const
  · exact measurableSet_le (((((hm (k+1)).sub (hm k)).norm.pow_const 2).div_const _).sub_const _).norm
      measurable_const
  · exact measurableSet_lt measurable_const
      (cm.measurable.comp (((hm k).sub hx).prodMk ((hm (k+1)).sub hx)))

lemma measurable_fans (hc : Measurable c) (hx : Measurable x)
    {p : α → (Fin 6 → Plane) → Prop}
    (hp : MeasurableSet {z : α × (Fin 6 → Plane) | p z.1 z.2}) :
    MeasurableSet {a | x a ∈ (c a).1 ∧ ∃ v, fan ℓ q (c a) (x a) v ∧ p a v} := by
  have he : {a | ∃ v, fan ℓ q (c a) (x a) v ∧ p a v} =
      {a | ∃ v, (∀ i, v i ∈ (c a).1) ∧ (fan ℓ q (c a) (x a) v ∧ p a v)} := by
    ext a
    constructor
    · rintro ⟨v, h, h'⟩
      refine ⟨v, fun i => ?_, h, h'⟩
      have h1 : v i ∈ nbrs ℓ (c a).1 (x a) := h.2.1 ▸ mem_range_self i
      exact h1.1
    · rintro ⟨v, _, h⟩; exact ⟨v, h⟩
  rw [ofPred_and, he]
  refine ((hc.prodMk hx) measurableSet_mem).inter ?_
  apply exists_pts hc
  exact (fan_meas (hc.comp measurable_fst) (hx.comp measurable_fst) measurable_snd).inter hp

lemma measurable_hex (hc : Measurable c) (hx : Measurable x) :
    MeasurableSet {a | Exp.HexAt ℓ q (c a).1 (x a)} := by
  simpa only [and_true, fan, Exp.HexAt] using measurable_fans (ℓ := ℓ) (q := q)
    hc hx (p := fun _ _ => True) (by simp)

lemma measurable_bond : Measurable bond := by
  have h : Continuous toC := by
    rw [show toC = fun x : Plane => (x 0 : ℂ) + x 1 * Complex.I from
      funext fun x => (Complex.re_add_im (toC x)).symm]
    fun_prop
  exact (h.measurable.div (Complex.continuous_ofReal.measurable.comp measurable_norm)).pow_const 6

lemma measurable_psi (hc : Measurable c) (hx : Measurable x) :
    Measurable fun a => psi6 ℓ q (c a).1 (x a) := by
  intro B hB
  let f := fun (a : α) (v : Fin 6 → Plane) => (1 / 6 : ℂ) * ∑ k, bond (v k - x a)
  have hm : Measurable (Function.uncurry f) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_bond.comp
      (((measurable_pi_apply i).comp measurable_snd).sub (hx.comp measurable_fst)))
  have e : (fun a => psi6 ℓ q (c a).1 (x a)) ⁻¹' B =
      {a | x a ∈ (c a).1 ∧ ∃ v, fan ℓ q (c a) (x a) v ∧ f a v ∈ B} ∪
      ({a | Exp.HexAt ℓ q (c a).1 (x a)}ᶜ ∩ {_a : α | (0 : ℂ) ∈ B}) := by
    ext a
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · intro ha
      by_cases h : Exp.HexAt ℓ q (c a).1 (x a)
      · obtain ⟨v, hv⟩ := h.2
        rw [psi_eq h hv.1 hv.2.1] at ha
        exact Or.inl ⟨h.1, v, hv, ha⟩
      · exact Or.inr ⟨h, by simpa [psi6, h] using ha⟩
    · rintro (⟨h, v, hv, hb⟩ | ⟨h, hb⟩)
      · rw [psi_eq (ℓ := ℓ) (q := q) (S := (c a).1) (x := x a) ⟨h, v, hv⟩ hv.1 hv.2.1]
        exact hb
      · change ¬ Exp.HexAt ℓ q (c a).1 (x a) at h
        simpa [psi6, h] using hb
  rw [e]
  exact (measurable_fans hc hx (p := fun a v => f a v ∈ B) (hm hB)).union
    ((measurable_hex hc hx).compl.inter (measurable_const hB))

theorem measurable_mark (hc : Measurable c) (hz : Measurable z) :
    Measurable fun a => markAt ℓ q (c a).1 (z a) := by
  intro B hB
  have h1 := measurable_closest (ℓ := ℓ) (hc.comp measurable_fst) (hz.comp measurable_fst) measurable_snd
  have h2 := measurable_psi (ℓ := ℓ) (q := q) (hc.comp measurable_fst) measurable_snd
  have e : (fun a => markAt ℓ q (c a).1 (z a)) ⁻¹' B =
      {a | ∃ y ∈ (c a).1, IsClosest ℓ (c a).1 (z a) y ∧ psi6 ℓ q (c a).1 y ∈ B} ∪
      ({a | ∃ y ∈ (c a).1, IsClosest ℓ (c a).1 (z a) y}ᶜ ∩ {_a : α | (0 : ℂ) ∈ B}) := by
    ext a
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    by_cases h : ∃ y, IsClosest ℓ (c a).1 (z a) y
    · obtain ⟨y, hy⟩ := h
      rw [mark_eq hy]
      constructor
      · exact fun a => Or.inl ⟨y, hy.1, hy, a⟩
      · rintro (⟨w, _, hw, hb⟩ | ⟨h, _⟩)
        · rwa [closest_unique hy hw]
        · exact absurd ⟨y, hy.1, hy⟩ h
    · simp [markAt, show ∀ y, ¬ IsClosest ℓ (c a).1 (z a) y from not_exists.mp h]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.inter (MeasurableSet.compl ?_) (measurable_const hB))
  · apply exists_pt hc
    exact h1.inter (h2 hB)
  · apply exists_pt hc
    exact h1

def product (ℓ q : ℝ) (z w : Plane) (S : Config) :=
  markAt ℓ q S.1 z * conj (markAt ℓ q S.1 w)

lemma product_norm (ℓ q : ℝ) (z w : Plane) (S : Config) : ‖product ℓ q z w S‖ ≤ 1 := by
  rw [product, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mark _ _ _ _)).trans (norm_mark _ _ _ _)

lemma product_meas (ℓ q : ℝ) (z w : Plane) : Measurable (product ℓ q z w) :=
  (measurable_mark measurable_id measurable_const).mul
    (Complex.continuous_conj.measurable.comp (measurable_mark measurable_id measurable_const))

theorem product_integrable (ℓ q : ℝ) (z w : Plane) (P : Measure Config) [IsFiniteMeasure P] :
    Integrable (product ℓ q z w) P :=
  ⟨(product_meas _ _ _ _).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (product_norm ℓ q z w))⟩

end LJ.Exp.Six
