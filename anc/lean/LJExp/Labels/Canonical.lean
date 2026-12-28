import LJExp.Labels.Order

/-! # Lexicographic ordering of the fixed particles

The source index breaks ties only for coincident positions. In particular
the code is defined even on the diagonals of the configuration space.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ

variable {ι : Type} [Fintype ι] {K : ι → Prop} {ℓ τ t q R ε : ℝ}

def positionKey (x : ι → Plane) (i : Subtype K) : ℝ ×ₗ ℝ ×ₗ Fin (kCount K) :=
  toLex (x i.val 0,toLex (x i.val 1,Fintype.equivFin _ i))

lemma position_injective (x : ι → Plane) : Injective (positionKey (K := K) x) := by
  intro i j he
  simp only [positionKey,toLex_inj,Prod.mk.injEq] at he
  exact (Fintype.equivFin _).injective (congrArg Prod.snd he.2)

def Sorted (x : ι → Plane) (e : Fin (kCount K) ≃ Subtype K) :=
  ∀ i j, i < j → positionKey x (e i) < positionKey x (e j)

lemma sorted_unique (x : ι → Plane) (K : ι → Prop) :
    ∃! e : Fin (kCount K) ≃ Subtype K, Sorted x e := by
  let _ : LinearOrder (Subtype K) := LinearOrder.lift' _ (position_injective (K := K) x)
  have hc : (Finset.univ : Finset (Subtype K)).card = kCount K := Finset.card_univ
  let f := Finset.univ.orderEmbOfFin hc
  have hs : Surjective f := by
    intro i
    have hi : i ∈ Set.range f := by
      rw [show Set.range f = _ from Finset.univ.range_orderEmbOfFin hc]
      exact Finset.mem_univ _
    exact hi
  refine ⟨Equiv.ofBijective f ⟨f.injective,hs⟩,fun _ _ he => f.strictMono he,?_⟩
  intro e he
  have hm : StrictMono e := fun i j hij => he i j hij
  exact Equiv.ext (congrFun (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) hm))

def sorted (K : ι → Prop) (x : ι → Plane) := (sorted_unique x K).choose

lemma sorted_borel (e : Fin (kCount K) ≃ Subtype K) : MeasurableSet {x | Sorted x e} := by
  unfold Sorted
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases h : i < j
  swap
  · simp [h]
  simp only [h,true_implies,positionKey,Prod.Lex.toLex_lt_toLex]
  have m (i) (b : Fin 2) : Measurable (fun x : ι → Plane => x (e i).val b) :=
    (show Continuous (fun x : ι → Plane => x (e i).val b) by fun_prop).measurable
  exact (measurableSet_lt (m i 0) (m j 0)).union ((measurableSet_eq_fun (m i 0) (m j 0)).inter
    ((measurableSet_lt (m i 1) (m j 1)).union ((measurableSet_eq_fun (m i 1) (m j 1)).inter
      (MeasurableSet.const _))))

def canonical (h : Parameters τ t q R ε) (z : Domain K ℓ τ R) :=
  encode h (sorted K z.1) z

theorem canonical_measurable (K : ι → Prop) (h : Parameters τ t q R ε)
    [MeasurableSpace (Bits × (Sites (kCount K) (lCount K) ≃ ι))] :
    Measurable (canonical (K := K) (ℓ := ℓ) h) := by
  let β := Bits × (Sites (kCount K) (lCount K) ≃ ι)
  intro s _
  have eq : canonical (K := K) (ℓ := ℓ) h ⁻¹' s =
      ⋃ e : Fin (kCount K) ≃ Subtype K, {z : Domain K ℓ τ R | Sorted z.1 e} ∩
        (encode h e ⁻¹' s) := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · exact fun hz => ⟨_,(sorted_unique z.1 K).choose_spec.1,hz⟩
    · rintro ⟨e,he,hz⟩
      have he' : e = sorted K z.1 := (sorted_unique z.1 K).choose_spec.2 e he
      subst e; exact hz
  rw [eq]
  apply MeasurableSet.iUnion
  intro e
  exact ((sorted_borel e).preimage measurable_subtype_coe).inter
    ((@encode_measurable ι K _ ℓ τ t q R ε _ h e ⊤) (show @MeasurableSet β ⊤ s from trivial))

theorem domain_borel (K : ι → Prop) (ℓ τ R : ℝ) :
    MeasurableSet {x : ι → Plane | K = border τ R (Gen.resc ℓ x)} := by
  have hm : Measurable (fun x : ι → Plane => Gen.resc ℓ x) :=
    measurable_pi_iff.mpr fun i => (measurable_const (a := aLJ/ℓ)).smul (measurable_pi_apply i)
  exact hm (border_borel K τ R)

/-- Global word on arbitrary input arrays, before fixing `K` or either count. -/
def code (ℓ : ℝ) (h : Parameters τ t q R ε) (x : ι → Plane) : Bits :=
  (canonical h (⟨x,rfl⟩ : Domain (border τ R (Gen.resc ℓ x)) ℓ τ R)).1

theorem code_measurable (ℓ : ℝ) (h : Parameters τ t q R ε) [MeasurableSpace Bits] :
    Measurable (code (ι := ι) ℓ h) := by
  intro s _
  have all (K : ι → Prop) : MeasurableSet {x : ι → Plane |
      K = border τ R (Gen.resc ℓ x) ∧ code ℓ h x ∈ s} := by
    let A := {x : ι → Plane | K = border τ R (Gen.resc ℓ x)}
    let T := {z : Domain K ℓ τ R | (canonical h z).1 ∈ s}
    have ht : MeasurableSet T :=
      (@canonical_measurable ι _ ℓ τ t q R ε K h ⊤) (show @MeasurableSet _ ⊤
        {d : Bits × (Sites (kCount K) (lCount K) ≃ ι) | d.1 ∈ s} from trivial)
    have eq : {x : ι → Plane | K = border τ R (Gen.resc ℓ x) ∧ code ℓ h x ∈ s} =
        (Subtype.val : A → _) '' T := by
      ext x
      constructor
      · rintro ⟨rfl,hx⟩; exact ⟨⟨x,rfl⟩,hx,rfl⟩
      · rintro ⟨⟨x,hx⟩,ht,rfl⟩
        change K = border τ R (Gen.resc ℓ x) at hx
        subst K; exact ⟨rfl,ht⟩
    rw [eq]
    exact (MeasurableEmbedding.subtype_coe (domain_borel K ℓ τ R)).measurableSet_image.mpr ht
  have eq : code (ι := ι) ℓ h ⁻¹' s = ⋃ K : ι → Prop, {x : ι → Plane |
      K = border τ R (Gen.resc ℓ x) ∧ code ℓ h x ∈ s} := by
    ext x; simp
  rw [eq]
  exact MeasurableSet.iUnion all

end LJ.Exp.Labels
