import LJExp.Labels.Order

/-! # Cancellation of the free factorial in a fixed-coordinate integral

The Boltzmann density can include symmetric cutoffs and the box indicator.
There is no assumption on the separation or position of the fixed points.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Labels
open LJ

variable {k l : ℕ} {ℓ τ t q R ε : ℝ} {a : Fin k → Plane}

def move (k : ℕ) (σ : Equiv.Perm (Fin l)) : Equiv.Perm (Sites k l) :=
  Equiv.sumCongr (Equiv.refl _) σ

lemma move_fixes (k : ℕ) (σ : Equiv.Perm (Fin l)) : Fixes (pins k l) (move k σ) := by
  rintro (i|i) hi
  · rfl
  · exact False.elim hi

lemma all_moves {π : Equiv.Perm (Sites k l)} (hp : Fixes (pins k l) π) :
    ∃ σ : Equiv.Perm (Fin l), move k σ = π := by
  have aux (j : Fin l) : ∃ i, π (.inr j) = Sum.inr i := by
    have hn : ¬ pins k l (π (.inr j)) := mt (hp.iff _).mp id
    cases he : π (.inr j) with
    | inl i => rw [he] at hn; exact False.elim (hn trivial)
    | inr i => exact ⟨i,rfl⟩
  choose f hf using aux
  have hi : Injective f := fun i j he => Sum.inr.inj (π.injective (by rw [hf,hf,he]))
  refine ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,Equiv.Perm.ext ?_⟩
  rintro (i|j)
  · exact (hp (.inl i) trivial).symm
  · exact (hf j).symm

lemma move_elim (a : Fin k → Plane) (x : Fin l → Plane) (σ : Equiv.Perm (Fin l)) :
    Sum.elim a x ∘ move k σ = Sum.elim a (x ∘ σ) := by
  funext i; cases i <;> rfl

def raw (ℓ τ R : ℝ) (a : Fin k → Plane) (l : ℕ) : Set (Fin l → Plane) :=
  {x | pins k l = border τ R (Gen.resc ℓ (Sum.elim a x))}

def slice (ℓ τ t R ε : ℝ) (a : Fin k → Plane) (l : ℕ) (w : language k) : Set (Fin l → Plane) :=
  {x | Physical (pins k l) ℓ τ t R ε w.val (Sum.elim a x)}

lemma slice_borel (ℓ τ t R ε : ℝ) (a : Fin k → Plane) (l : ℕ) (w : language k) :
    MeasurableSet (slice ℓ τ t R ε a l w) := by
  have hm : Measurable (fun x : Fin l → Plane => Sum.elim a x) := by
    apply measurable_pi_iff.mpr
    rintro (i|j)
    · exact measurable_const
    · exact measurable_pi_apply j
  exact hm (physical_borel _ _ _ _ _ _ _)

lemma slice_unique (h : Parameters τ t q R ε) {x : Fin l → Plane}
    {w v : language k} {σ π : Equiv.Perm (Fin l)}
    (hx : x ∘ σ ∈ slice ℓ τ t R ε a l w) (hy : x ∘ π ∈ slice ℓ τ t R ε a l v) :
    σ = π ∧ w = v := by
  have ho (b : language k) (s : Equiv.Perm (Fin l))
      (hb : x ∘ s ∈ slice ℓ τ t R ε a l b) :
      Labelled (pins k l) τ t R ε b.1 (Gen.resc ℓ (Sum.elim a x) ∘ move k s) := by
    rw [show Gen.resc ℓ (Sum.elim a x) ∘ move k s = Gen.resc ℓ (Sum.elim a (x ∘ s)) from
      congrArg (Gen.resc ℓ) (move_elim a x s)]
    exact hb
  let z : Stratum (pins k l) τ R := ⟨Gen.resc ℓ (Sum.elim a x),by
    have hk := perm_border (ho _ _ hx).border_eq (fixes_inv (move_fixes k σ))
    rwa [comp_assoc, show (move k σ) ∘ (move k σ).symm = id by ext; simp,comp_id] at hk⟩
  have he : (w.val,move k σ) = (v.val,move k π) := (labelling h z).unique
    ⟨move_fixes k σ,ho _ _ hx⟩ ⟨move_fixes k π,ho _ _ hy⟩
  have e := Prod.mk.inj he
  exact ⟨Equiv.Perm.ext fun i => Sum.inr.inj (DFunLike.congr_fun e.2 (.inr i)),Subtype.ext e.1⟩

lemma raw_eq (h : Parameters τ t q R ε) (ℓ : ℝ) (a : Fin k → Plane) (l : ℕ) :
    raw ℓ τ R a l =
      ⋃ σ : Equiv.Perm (Fin l), ⋃ w : language k, {x | x ∘ σ ∈ slice ℓ τ t R ε a l w} := by
  ext x
  simp only [mem_iUnion,mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨⟨w,π⟩,⟨hp,hw⟩,_⟩ :=
      labelling h (⟨Gen.resc ℓ (Sum.elim a x),hx⟩ : Stratum (pins k l) τ R)
    obtain ⟨σ,rfl⟩ := all_moves hp
    obtain ⟨p,rfl,hw⟩ := hw
    refine ⟨σ,⟨word p,l,p,rfl⟩,?_⟩
    change Physical _ _ _ _ _ _ (word p) (Sum.elim a (x ∘ σ))
    rw [← move_elim]
    exact ⟨p,rfl,hw⟩
  · rintro ⟨σ,w,hw⟩
    change Physical _ _ _ _ _ _ _ (Sum.elim a (x ∘ σ)) at hw
    rw [← move_elim] at hw
    have hk : pins k l = border τ R (Gen.resc ℓ (Sum.elim a x) ∘ move k σ) :=
      Labelled.border_eq hw
    have hk' := perm_border hk (fixes_inv (move_fixes k σ))
    rw [comp_assoc,show (move k σ) ∘ (move k σ).symm = id by ext; simp,comp_id] at hk'
    exact hk'

-- Change of variables as in `LJ.Exp.Comparison.perm_integral`.
lemma permute_slice {F : (Fin l → Plane) → ℝ≥0∞} (hf : ∀ σ : Equiv.Perm (Fin l),
    ∀ x, F (x ∘ σ) = F x) (σ : Equiv.Perm (Fin l)) (A : Set (Fin l → Plane)) :
    ∫⁻ x in {x | x ∘ σ ∈ A}, F x = ∫⁻ x in A, F x := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin l => Plane) σ).symm
  have he : MeasurePreserving e :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin l => Plane) σ).symm _
  have eq : ⇑e = fun x => x ∘ σ := by
    funext x i
    have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin l => Plane) σ (e x) i
    change (e.symm (e x)) (σ i) = e x i at h
    rw [e.symm_apply_apply] at h
    exact h.symm
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding F A,eq]
  simp only [hf]; rfl

/-- Exact free factorial cancellation for a symmetric nonnegative density. -/
theorem slice_decomposition (h : Parameters τ t q R ε) (ℓ : ℝ) (a : Fin k → Plane)
    {F : (Fin l → Plane) → ℝ≥0∞} (hf : ∀ σ : Equiv.Perm (Fin l), ∀ x, F (x ∘ σ) = F x) :
    (l.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x in raw ℓ τ R a l, F x) =
      ∑' w : language k, ∫⁻ x in slice ℓ τ t R ε a l w, F x := by
  let T := fun (σ : Equiv.Perm (Fin l)) (w : language k) =>
    {x | x ∘ σ ∈ slice ℓ τ t R ε a l w}
  have hm (σ w) : MeasurableSet (T σ w) := by
    have hm' : Measurable (fun x : Fin l → Plane => x ∘ σ) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
    exact hm' (slice_borel _ _ _ _ _ _ _ w)
  have hd (σ) : Pairwise (onFun Disjoint (T σ)) := fun _ _ hne =>
    disjoint_left.mpr fun _ hx hy => hne (slice_unique h hx hy).2
  have hd' : Pairwise (onFun Disjoint (fun σ => ⋃ w, T σ w)) := by
    intro σ π hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hy
    exact hne (slice_unique h hw hv).1
  have hs (σ) : (∫⁻ x in ⋃ w, T σ w, F x) =
      ∑' w, ∫⁻ x in slice ℓ τ t R ε a l w, F x := by
    rw [lintegral_iUnion (hm σ) (hd σ)]
    exact tsum_congr fun w => permute_slice hf σ _
  rw [raw_eq h,lintegral_iUnion (fun σ => MeasurableSet.iUnion (hm σ)) hd',tsum_fintype]
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast l.factorial_ne_zero)
    (ENNReal.natCast_ne_top _),one_mul]

def weight (w : language k) := ENNReal.ofReal ((1/2 : ℝ)^w.val.length)

lemma weight_sum (k : ℕ) : (∑' w : language k, weight w) ≤ 1 := by
  have hs : Summable (fun w : language k => (1/2 : ℝ)^w.val.length) := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using
      (word_prefix k).summable_one_div_card_pow_length
  unfold weight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact (ENNReal.ofReal_le_ofReal (word_kraft k)).trans_eq ENNReal.ofReal_one

/-- Reduction used in the reward upper bound. After a per-word estimate
there is no further sum loss, even when the free count is unbounded. -/
theorem slice_upper (h : Parameters τ t q R ε) (ℓ : ℝ) (a : Fin k → Plane)
    (F : ∀ l : ℕ, (Fin l → Plane) → ℝ≥0∞)
    (hf : ∀ l (σ : Equiv.Perm (Fin l)) x, F l (x ∘ σ) = F l x)
    {U : ℝ≥0∞} (hu : ∀ l w, (∫⁻ x in slice ℓ τ t R ε a l w, F l x) ≤ weight w * U) :
    (∑' l, (l.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in raw ℓ τ R a l, F l x) ≤ U := by
  have b (w : language k) : (∑' l, ∫⁻ x in slice ℓ τ t R ε a l w, F l x) ≤ weight w * U := by
    by_cases he : ∃ l, (slice ℓ τ t R ε a l w).Nonempty
    · obtain ⟨l,x,hx⟩ := he
      have hn (j : ℕ) (hj : j ≠ l) : slice ℓ τ t R ε a j w = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        have hc := word_count (K := pins k j) (K' := pins k l) h
          (x := Gen.resc ℓ (Sum.elim a y)) (y := Gen.resc ℓ (Sum.elim a x))
          (w := w.val) hy hx (by rw [pins_k,pins_k])
        rw [pins_l,pins_l] at hc
        exact hj hc
      rw [tsum_eq_single l (fun j hj => by rw [hn j hj]; simp)]
      exact hu _ _
    · have hn (l) : slice ℓ τ t R ε a l w = ∅ := not_nonempty_iff_eq_empty.mp (not_exists.mp he l)
      simp [hn]
  simp_rw [slice_decomposition h ℓ a (hf _)]
  rw [ENNReal.tsum_comm]
  apply (ENNReal.tsum_le_tsum b).trans
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (weight_sum k) U).trans_eq (one_mul U)

end LJ.Exp.Labels
