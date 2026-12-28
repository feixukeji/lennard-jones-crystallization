import LJExp.Labels.Scale

/-! # From arbitrary input indices to fixed and free labels

The receiving end knows the ordered fixed particles. We may use any
prescribed enumeration of them. The binary language for `k` is common
to all configurations and all numbers of free particles.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι κ : Type} {K : ι → Prop} {x : ι → Plane} {k l : ℕ} {ℓ τ t q R ε : ℝ}

lemma hex_equiv (e : κ ≃ ι) (i : κ) :
    Hexagonal τ (x ∘ e) i ↔ Hexagonal τ x (e i) := by
  constructor
  · rintro ⟨ν,h⟩
    exact ⟨_,h.map e e.bijective (by intro _ _; rfl)⟩
  · rintro ⟨ν,h⟩
    have he := h.map (y' := x ∘ e) e.symm e.symm.bijective (by intro _ _; simp)
    rw [e.symm_apply_apply] at he
    exact ⟨_,he⟩

lemma border_equiv (e : κ ≃ ι) (i : κ) :
    border τ R (x ∘ e) i ↔ border τ R x (e i) := by
  constructor
  · rintro ⟨j,hj,hd⟩
    exact ⟨e j,mt (hex_equiv e j).mpr hj,hd⟩
  · rintro ⟨j,hj,hd⟩
    refine ⟨e.symm j,?_,by simpa using hd⟩
    rwa [hex_equiv,e.apply_symm_apply]

variable [Fintype ι]

def splitSites (e : Fin k ≃ Subtype K) : Sites k (lCount K) ≃ ι :=
  (Equiv.sumCongr e (Fintype.equivFin {i // ¬K i}).symm).trans (Equiv.sumCompl K)

lemma split_border (e : Fin k ≃ Subtype K) (hk : K = border τ R x) :
    pins k (lCount K) = border τ R (x ∘ splitSites e) := by
  funext i
  rw [propext (border_equiv (splitSites e) i),← hk]
  cases i with
  | inl j => exact propext (iff_of_true trivial (e j).2)
  | inr j => exact propext (iff_of_false id ((Fintype.equivFin {i // ¬ K i}).symm j).2)

def Ordered (e : Fin k ≃ Subtype K) (ℓ τ t R ε : ℝ) (x : ι → Plane)
    (d : Bits × (Sites k (lCount K) ≃ ι)) :=
  (∀ i, d.2 (.inl i) = (e i).1) ∧ Physical (pins k (lCount K)) ℓ τ t R ε d.1 (x ∘ d.2)

theorem order_exists (h : Parameters τ t q R ε) (e : Fin k ≃ Subtype K)
    (hk : K = border τ R (Gen.resc ℓ x)) :
    ∃! d, Ordered e ℓ τ t R ε x d := by
  let a := splitSites e
  let z : Stratum (pins k (lCount K)) τ R := ⟨Gen.resc ℓ x ∘ a,split_border e hk⟩
  obtain ⟨⟨w,σ⟩,⟨hs,hx⟩,hu⟩ := labelling h z
  refine ⟨(w,σ.trans a),⟨fun i => ?_,hx⟩,?_⟩
  · change a (σ (.inl i)) = _
    rw [show σ (.inl i) = .inl i from hs _ trivial]
    rfl
  rintro ⟨w',b⟩ ⟨hb,hy⟩
  have hf : Fixes (pins k (lCount K)) (b.trans a.symm) := by
    rintro (i|j) hi
    · exact a.symm_apply_eq.mpr (hb i)
    · exact False.elim hi
  have he : (w',b.trans a.symm) = (w,σ) := hu _ ⟨hf,by
    change Labelled _ _ _ _ _ w' ((Gen.resc ℓ x ∘ a) ∘ b.trans a.symm)
    rw [show (Gen.resc ℓ x ∘ a) ∘ b.trans a.symm = Gen.resc ℓ x ∘ b by funext; simp]
    exact hy⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact Prod.ext rfl (by ext; simp)

abbrev Domain (K : ι → Prop) (ℓ τ R : ℝ) :=
  {x : ι → Plane // K = border τ R (Gen.resc ℓ x)}

def encode (h : Parameters τ t q R ε) (e : Fin k ≃ Subtype K) (z : Domain K ℓ τ R) :
    Bits × (Sites k (lCount K) ≃ ι) := (order_exists h e z.2).choose

theorem encode_spec (h : Parameters τ t q R ε) (e : Fin k ≃ Subtype K)
    (z : Domain K ℓ τ R) :
    Ordered e ℓ τ t R ε z.1 (encode h e z) ∧ (encode h e z).1 ∈ language k := by
  have ho : Ordered e ℓ τ t R ε z.1 (encode h e z) := (order_exists h e z.2).choose_spec.1
  obtain ⟨p,hp,_⟩ := ho.2
  exact ⟨ho,lCount K,p,hp⟩

theorem encode_measurable (h : Parameters τ t q R ε) (e : Fin k ≃ Subtype K)
    [MeasurableSpace (Bits × (Sites k (lCount K) ≃ ι))] :
    Measurable (encode (ℓ := ℓ) h e) := by
  apply measurable_to_countable'
  intro d
  have eq : encode (ℓ := ℓ) h e ⁻¹' {d} =
      {z : Domain K ℓ τ R | Ordered e ℓ τ t R ε z.1 d} := by
    ext z
    exact ⟨fun hz => (show encode h e z = d from hz) ▸ (encode_spec h e z).1,
      fun hz => ((order_exists h e z.2).choose_spec.2 d hz).symm⟩
  rw [eq]
  have hm : Measurable (fun z : Domain K ℓ τ R => z.1 ∘ d.2) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (d.2 i)).comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter (hm (physical_borel _ _ _ _ _ _ d.1))

end LJ.Exp.Labels
