import LJExp.Dictionary.Fiber

/-! # A measurable cover for `Comparison.Slices`

Before fixing coordinates we allow precisely the labelled configurations
in the square, with distinct sites and with the required excess cutoff.
After fixing them, take one set for each binary word.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {d : Box} {p : Geometry} {R ε θ U γ : ℝ}

def family (d : Box) (p : Geometry) (s : Finset (Fin N)) : Set (Fin N → Plane) :=
  {x | Admissible d x ∧ ∃ w : Words (fixed s), Physical d p s w.val x}

theorem family_borel (h : Regime d) (p : Geometry) (s : Finset (Fin N)) :
    MeasurableSet (family d p s) := by
  have he : MeasurableSet {x | ∃ w : Words (fixed s), Physical d p s w.val x} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun w => Labels.physical_borel _ _ _ _ _ _ w.val
  exact (admissible_borel h).inter he

theorem cover (h : Regime d) (p : Geometry) (x : Fin N → Plane) (hx : Admissible d x) :
    ∃ σ, Comparison.reorder σ x ∈ ⋃ s, family d p s := by
  let s := Finset.univ.filter (Labels.border p.τ p.r (Gen.resc d.ℓ x))
  have hk : fixed s = Labels.border p.τ p.r (Gen.resc d.ℓ x) := by
    funext i; simp [s,fixed]
  obtain ⟨⟨w,σ⟩,⟨_,hw⟩,_⟩ := Labels.labelling p.ok
    (⟨Gen.resc d.ℓ x,hk⟩ : Labels.Stratum (fixed s) p.τ p.r)
  have hmem : w ∈ Words (fixed s) := by
    obtain ⟨b,hb,_⟩ := hw
    exact ⟨b,hb⟩
  exact ⟨σ,mem_iUnion.mpr ⟨s,hx.reorder h σ,⟨w,hmem⟩,hw⟩⟩

lemma sliced_family (d : Box) (p : Geometry) (s : Finset (Fin N)) (a : s → Plane) :
    Comparison.slice s (family d p s) a =
      ⋃ w : Words (fixed s), (Fiber.mk s a w).sites d p := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨hi,w,hw⟩
    exact ⟨w,hi,hw⟩
  · rintro ⟨w,hi,hw⟩
    exact ⟨hi,w,hw⟩

def bill (U γ : ℝ) (c : Fiber N) := U - γ*c.k - price c.w.val

/-- Direct interface, for any density supported on the low-excess
sector. Only positive-volume classes require an estimate. -/
theorem slices_on (h : Regime d) (p : Geometry) {F : (Fin N → Plane) → ℝ≥0∞}
    (hf : ∀ x, Injective x → (∀ i, x i ∈ Local.square 0 d.L) → F x ≠ 0 → InSector d x)
    (hc : ∀ c : Fiber N, volume (c.sites d p) ≠ 0 →
      (∫⁻ z in c.sites d p, F (c.X z)) ≤ ENNReal.ofReal (Real.exp (bill U γ c))) :
    Comparison.Slices F d.L γ U := by
  refine ⟨family d p,fun x hi hx hn => cover h p x ⟨hi,hx,hf _ hi hx hn⟩,
    fun s => ⟨family_borel h p s,fun _ hx i => hx.1.2.1 i,?_⟩⟩
  intro a _
  refine enumerate (μ := volume) (f := fun z => F ((Comparison.split s).symm (a,z)))
    (U := U - γ*s.card) (fun w : Words (fixed s) => (Fiber.mk s a w).sites d p)
    (sliced_family d p s a).subset ?_
  intro w
  let c := Fiber.mk s a w
  by_cases hz : volume (c.sites d p) = 0
  · change (∫⁻ z in c.sites d p, F (c.X z)) ≤ _
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  exact hc c hz

theorem slices (h : Regime d) (p : Geometry) {F : (Fin N → Plane) → ℝ≥0∞}
    (hf : ∀ x, F x ≠ 0 → LowExcess d x)
    (hc : ∀ c : Fiber N, volume (c.sites d p) ≠ 0 →
      (∫⁻ z in c.sites d p, F (c.X z)) ≤ ENNReal.ofReal (Real.exp (bill U γ c))) :
    Comparison.Slices F d.L γ U :=
  slices_on h p (fun x _ _ hx => Or.inr (hf x hx)) hc

lemma restricted_support (d : Box) (R ε θ : ℝ) (x : Fin N → Plane)
    (hx : d.weight R ε θ N x ≠ 0) : LowExcess d x := by
  by_contra hn
  exact hx (ite_eq_right hn)

theorem restricted_slices (h : Regime d) (p : Geometry)
    (hc : ∀ c : Fiber N, volume (c.sites d p) ≠ 0 →
      (∫⁻ z in c.sites d p, d.weight R ε θ N (c.X z)) ≤ ENNReal.ofReal (Real.exp (bill U γ c))) :
    Comparison.Slices (d.weight R ε θ N) d.L γ U :=
  slices h p (restricted_support d R ε θ) hc

end LJ.Exp.Dictionary
