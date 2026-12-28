import LJExp.Labels.Expected
import LJExp.Labels.Delete
import LJExp.Labels.Test
import LJExp.Labels.Slice
import LJExp.Labels.Canonical

/-!
# Labelling and coding in Appendix A (Lemma `lem:code`)

`lemma_code` packages the result for arbitrary finite input indices and
arbitrary positive spacing `ℓ`. `τ,t,q` denote `τ,τ₀,q_*`. All physical
coordinates are normalised by `Gen.resc ℓ` for the local tests and the
strain, as in `LJ.Exp.Finite.hexCount`. `k` ordered fixed particles are
followed by `l` labelled free particles in `Sites k l`.

* Graph: encode horizontal and vertical first returns from fixed flags.
  Close the partial matching under the two commuting translations and
  descend it to particles. Bad centres have no records.
   The graph and return arguments here work for finite configurations
   with a boundary. A directed flag records a particle and a direction.
* Directions: sum oriented areas of the displacements. This controls
  all edge coordinates by a linear residual. Each signed prediction
  update enforces a half-space condition shared by the class mean.
* `code` is a global measurable binary word; `code_config` starts from
  an arbitrary array. `encode` also works with any given anchor order.
  Only the word is charged. `Physical` is the set in labelled coordinates.
  `AtMean` includes the cost, both directions of relative control, the
  persistence of near-free stars and the failure counts at the mean.
* `entropy_cost` gives the Shannon estimate across all free counts.
  `slice_decomposition` cancels the free factorial in the integral;
  `slice_upper` reduces the sum to a per-class integral bound.
  `hexagonal_iff` and `twelve_errors` identify the test and strain.
  `trim_strain`, `kept_separated` and `AtMean.trim_clean` apply after
  deleting the second marked set, as in the reward argument.
-/

open Function MeasureTheory InformationTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {k l : ℕ}
  {ℓ τ t q R ε C B : ℝ} {x : ι → Plane}

lemma fixed_count (h : Parameters τ t q R ε) (e : Fin k ≃ Subtype K)
    (hk : K = border τ R (Gen.resc ℓ x)) :
    (k : ℝ) ≤ borderConst R * failures τ (Gen.resc ℓ x) := by
  have h1 := border_card (Gen.resc ℓ x) h.tau (by linarith [h.radius] : 0 ≤ R)
  rw [← hk,Nat.card_eq_fintype_card,← Fintype.card_congr e,Fintype.card_fin] at h1
  exact h1

/-- One universal dictionary. The encoder is measurable on each Borel
stratum, with the discrete measurable space on the word and permutation.
No graph, separation, integrability or energy estimate is an input. -/
structure CodeLemma (ℓ τ t q R ε C B : ℝ) (h : Parameters τ t q R ε) : Prop where
  prefixFree : ∀ k, IsPrefixFree (language k)
  kraft : ∀ k, ∑' w : language k, (1/2 : ℝ)^w.val.length ≤ 1
  constant : 0 < codeConst (aLJ/ℓ*C) ε
  measurable : ∀ {ι : Type} [Fintype ι] {K : ι → Prop} {k : ℕ} (e : Fin k ≃ Subtype K),
    MeasurableSet {x : ι → Plane | K = border τ R (Gen.resc ℓ x)} ∧
      @Measurable _ _ _ ⊤ (encode (ℓ := ℓ) h e)
  input : ∀ {ι : Type} [Fintype ι] {K : ι → Prop} {k : ℕ} (e : Fin k ≃ Subtype K)
      (z : Domain K ℓ τ R),
    (k : ℝ) ≤ borderConst R * failures τ (Gen.resc ℓ z.1) ∧
    (encode h e z).1 ∈ language k ∧
    Ordered e ℓ τ t R ε z.1 (encode h e z) ∧
    ∀ d, Ordered e ℓ τ t R ε z.1 d → d = encode h e z
  borel : ∀ k l w, MeasurableSet {x | Physical (pins k l) ℓ τ t R ε w x}
  count : ∀ {k l l' : ℕ} {w : Bits} {x : Sites k l → Plane} {y : Sites k l' → Plane},
    Physical (pins k l) ℓ τ t R ε w x → Physical (pins k l') ℓ τ t R ε w y → l = l'
  marks : ∀ {k l : ℕ} {w : Bits} {x y : Sites k l → Plane},
    Physical (pins k l) ℓ τ t R ε w x → Physical (pins k l) ℓ τ t R ε w y →
    Labels.marks (pins k l) τ t (Gen.resc ℓ x) = Labels.marks (pins k l) τ t (Gen.resc ℓ y)
  disjoint : ∀ {k l : ℕ} {w w' : Bits} {x : Sites k l → Plane} {σ : Equiv.Perm (Sites k l)},
    Fixes (pins k l) σ → Physical (pins k l) ℓ τ t R ε w x →
    Physical (pins k l) ℓ τ t R ε w' (x ∘ σ) → w = w' ∧ σ = Equiv.refl _
  relative : ∀ {k l : ℕ} {w : Bits} {x y : Sites k l → Plane},
    Physical (pins k l) ℓ τ t R ε w x → Physical (pins k l) ℓ τ t R ε w y →
    Same (pins k l) x y → Relative ε x y
  mean : ∀ {k l : ℕ} {w : Bits} {x : Sites k l → Plane}
      {P : Measure (Sites k l → Plane)} [IsProbabilityMeasure P],
    Physical (pins k l) ℓ τ t R ε w x → Square C B x →
    (∀ᵐ z ∂P, Physical (pins k l) ℓ τ t R ε w z ∧ Same (pins k l) x z) →
    let y := ∫ z, z ∂P
    AtMean (pins k l) τ t q R ε (aLJ/ℓ*C) B w (Gen.resc ℓ x) (Gen.resc ℓ y) ∧
    Relative ε x y ∧ Relative (ε/(1-ε)) y x

theorem lemma_code (ha : 0 < ℓ) (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C) :
    CodeLemma ℓ τ t q R ε C B h where
  prefixFree := word_prefix
  kraft := word_kraft
  constant := codeConst_pos _ _
  measurable e := ⟨domain_borel _ _ _ _,@encode_measurable _ _ _ _ _ _ _ _ _ _ h e ⊤⟩
  input e z := ⟨fixed_count h e z.2,(encode_spec h e z).2,(encode_spec h e z).1,
    (order_exists h e z.2).choose_spec.2⟩
  borel _ _ w := physical_borel _ _ _ _ _ _ w
  count := by
    intro k l l' w x y hx hy
    have e := word_count h hx hy (by rw [pins_k,pins_k])
    simpa only [pins_l] using e
  marks hx hy := Labelled.marks_eq hx hy h
  disjoint hs hx hy := Labelled.disjoint h hx hs hy
  relative hx hy hf := Physical.relative hx hy h ha hf
  mean hx hb hp := physical_mean ha h hB hC hx (hb.bounded hC hB) hp

/-- The concrete input form. The word includes the free count and both
failure masks. The last bound is evaluated at the mean of any law
supported on the same word and the same fixed positions. -/
theorem code_config (ha : 0 < ℓ) (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (x : ι → Plane) (hb : Square C B x) :
    let K := border τ R (Gen.resc ℓ x)
    let k := kCount K
    let l := lCount K
    let w := code ℓ h x
    (k : ℝ) ≤ borderConst R * failures τ (Gen.resc ℓ x) ∧ w ∈ language k ∧
    ∃ e : Sites k l ≃ ι, (∀ i, e (.inl i) = (sorted K x i).val) ∧
      Physical (pins k l) ℓ τ t R ε w (x ∘ e) ∧
      (∀ z, Physical (pins k l) ℓ τ t R ε w z → Same (pins k l) (x ∘ e) z →
        Relative ε (x ∘ e) z) ∧
      ∀ (P : Measure (Sites k l → Plane)) [IsProbabilityMeasure P],
        (∀ᵐ z ∂P, Physical (pins k l) ℓ τ t R ε w z ∧ Same (pins k l) (x ∘ e) z) →
        let y := ∫ z, z ∂P
        Relative (ε/(1-ε)) y (x ∘ e) ∧
        (w.length : ℝ) ≤ codeConst (aLJ/ℓ*C) ε * Real.log (2*B) *
          (k + strain q (Gen.resc ℓ y)) ∧
        ∀ i, (∃ j, ¬ pins k l j ∧ ‖y i-y j‖ ≤ R/3*ℓ) → Hexagonal q (Gen.resc ℓ y) i := by
  intro K k l w
  let z : Domain K ℓ τ R := ⟨x,rfl⟩
  let e := (canonical h z).2
  have H := lemma_code ha h hB hC
  obtain ⟨hk,hw,⟨ho,hx⟩,_⟩ := H.input (sorted K x) z
  refine ⟨hk,hw,e,ho,hx,fun _ hy => H.relative hx hy,?_⟩
  intro P hP hp y
  have hs : Square C B (x ∘ e) := by
    obtain ⟨a,Q,hQ⟩ := hb
    exact ⟨a,Q,fun i => hQ (e i)⟩
  obtain ⟨hm,_,hr⟩ := H.mean hx hs hp
  refine ⟨hr,?_,fun i hi => hm.clean i ((near_physical ha y i).mpr hi)⟩
  have hl := hm.length
  rw [pins_k] at hl
  exact hl

end LJ.Exp.Labels
