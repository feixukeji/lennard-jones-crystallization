import LJExp.Labels.Select
import LJExp.Labels.Length

/-! # Encoding finite configurations by a Borel choice of ordering

`Labelled` is indexed by the actual binary string. Its free permutations
are disjoint. `label` is a measurable map on the entire indicated stratum,
and the labelled coordinates are invariant under reordering the input.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

structure Parameters (τ t q R ε : ℝ) : Prop where
  small : τ ≤ t
  middle : t ≤ 1/50
  tol : τ + 5*ε ≤ q
  test : q ≤ 1/50
  radius : 10 ≤ R
  pos : 0 < ε
  upper : ε ≤ 1/100

variable {ι : Type} [Fintype ι] {K : ι → Prop} {τ t q R ε : ℝ}
  {p p' : Packet K} {x y : ι → Plane} {w w' : Bits}

lemma Parameters.tau (h : Parameters τ t q R ε) : τ ≤ 1/50 := h.small.trans h.middle

def Labelled (K : ι → Prop) (τ t R ε : ℝ) (w : Bits) (x : ι → Plane) :=
  ∃ p : Packet K, word p = w ∧ Cell τ t R ε p x

theorem labelled_borel (K : ι → Prop) (τ t R ε : ℝ) (w : Bits) :
    MeasurableSet {x | Labelled K τ t R ε w x} := by
  unfold Labelled
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter (cell_borel _ _ _ _ p)

lemma empty_packet [IsEmpty ι] (p p' : Packet K) : p = p' := by
  obtain ⟨m,d,l⟩ := p
  obtain ⟨m',d',l'⟩ := p'
  obtain rfl := Subsingleton.elim m m'
  obtain rfl := Subsingleton.elim d d'
  have h (w : Script K) : w = [] := by
    cases w with
    | nil => rfl
    | cons a => exact isEmptyElim a
  rw [h l,h l']

lemma packet_eq (h : Parameters τ t q R ε) (hx : Cell τ t R ε p x)
    (he : word p = word p') : p = p' := by
  cases isEmpty_or_nonempty ι with
  | inl hi => exact empty_packet _ _
  | inr hi =>
    have hk := k_pos hx.1.1 h.tau (by linarith [h.radius])
    simp only [word,hk.ne',↓reduceIte] at he
    exact prefix_eq (by rw [he])

lemma Labelled.border_eq (hx : Labelled K τ t R ε w x) : K = border τ R x :=
  let ⟨_,_,hp⟩ := hx; hp.1.1

lemma Labelled.same (hx : Labelled K τ t R ε w x) (h : Parameters τ t q R ε)
    (hp : word p = w) : Cell τ t R ε p x := by
  obtain ⟨p',he,hx⟩ := hx
  rwa [← packet_eq h hx (he.trans hp.symm)]

lemma Labelled.relative (hx : Labelled K τ t R ε w x) (hy : Labelled K τ t R ε w y)
    (h : Parameters τ t q R ε) (hf : ∀ i, K i → y i = x i) : Relative ε x y := by
  obtain ⟨p,hp,hx⟩ := hx
  exact hx.1.relative (hy.same h hp).1 h.tau h.pos hf

lemma Labelled.marks_eq (hx : Labelled K τ t R ε w x) (hy : Labelled K τ t R ε w y)
    (h : Parameters τ t q R ε) : marks K τ t x = marks K τ t y := by
  obtain ⟨p,hp,hx⟩ := hx
  exact hx.1.2.1.symm.trans (hy.same h hp).1.2.1

theorem Labelled.disjoint (h : Parameters τ t q R ε) (hx : Labelled K τ t R ε w x)
    {σ : Equiv.Perm ι} (hs : Fixes K σ) (hy : Labelled K τ t R ε w' (x ∘ σ)) :
    w = w' ∧ σ = Equiv.refl _ := by
  obtain ⟨p,rfl,hx⟩ := hx
  obtain ⟨p',rfl,hy⟩ := hy
  obtain ⟨rfl,hσ⟩ := hx.disjoint hs h.tau h.pos (by linarith [h.upper]) hy
  exact ⟨rfl,hσ⟩

theorem word_count {κ : Type} [Fintype κ] {K' : κ → Prop} {y : κ → Plane}
    (h : Parameters τ t q R ε) (hx : Labelled K τ t R ε w x)
    (hy : Labelled K' τ t R ε w y) (hk : kCount K = kCount K') :
    lCount K = lCount K' := by
  by_cases hz : kCount K = 0
  · have hz' := hk.symm.trans hz
    have h0 {α : Type} [Fintype α] {F : α → Prop} {a : α → Plane}
        (ha : F = border τ R a) (hf : kCount F = 0) : lCount F = 0 := by
      cases isEmpty_or_nonempty α with
      | inl => simp [lCount]
      | inr => exact False.elim ((k_pos ha h.tau (by linarith [h.radius])).ne' hf)
    rw [h0 hx.border_eq hz,h0 hy.border_eq hz']
  obtain ⟨p,rfl,_⟩ := hx
  obtain ⟨p',h',_⟩ := hy
  simp only [word,← hk,hz,↓reduceIte] at h'
  exact prefix_count (p := p) (p' := p') (by rw [h'])

abbrev Stratum (K : ι → Prop) (τ R : ℝ) := {x : ι → Plane // K = border τ R x}

theorem labelling (h : Parameters τ t q R ε) (x : Stratum K τ R) :
    ∃! d : Bits × Equiv.Perm ι, Fixes K d.2 ∧ Labelled K τ t R ε d.1 (x.1 ∘ d.2) := by
  obtain ⟨p,σ,hs,hx⟩ := cell_cover h.tau (by linarith [h.radius]) h.pos x.2 t
  refine ⟨(word p,σ),⟨hs,p,rfl,hx⟩,?_⟩
  rintro ⟨b,π⟩ ⟨hπ,p',hp',hy⟩
  obtain ⟨rfl,rfl⟩ := cell_unique h.tau h.pos (by linarith [h.upper]) hs hx hπ hy
  exact Prod.ext hp'.symm rfl

def label (h : Parameters τ t q R ε) (x : Stratum K τ R) : Bits × Equiv.Perm ι :=
  (labelling h x).choose

lemma label_spec (h : Parameters τ t q R ε) (x : Stratum K τ R) :
    Fixes K (label h x).2 ∧ Labelled K τ t R ε (label h x).1 (x.1 ∘ (label h x).2) :=
  (labelling h x).choose_spec.1

theorem label_measurable (K : ι → Prop) (h : Parameters τ t q R ε)
    [MeasurableSpace (Bits × Equiv.Perm ι)] :
    Measurable (label (K := K) h) := by
  apply measurable_to_countable'
  intro d
  have eq : label (K := K) h ⁻¹' {d} =
      {x : Stratum K τ R | Fixes K d.2 ∧ Labelled K τ t R ε d.1 (x.1 ∘ d.2)} := by
    ext x
    exact ⟨fun h' => (show label h x = d from h') ▸ label_spec h x,
      fun h' => ((labelling h x).choose_spec.2 d h').symm⟩
  rw [eq]
  have hm : Measurable (fun x : Stratum K τ R => x.1 ∘ d.2) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (d.2 i)).comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter (hm (labelled_borel K τ t R ε d.1))

theorem label_invariant (h : Parameters τ t q R ε) (x y : Stratum K τ R)
    (σ : Equiv.Perm ι) (hs : Fixes K σ) (he : y.1 = x.1 ∘ σ) :
    (label h x).1 = (label h y).1 ∧ x.1 ∘ (label h x).2 = y.1 ∘ (label h y).2 := by
  have hx := label_spec h x
  have hy := label_spec h y
  have hd : ((label h y).1,(label h y).2.trans σ) = label h x :=
    (labelling h x).choose_spec.2 _ ⟨fixes_comp hy.1 hs,by rw [he] at hy; exact hy.2⟩
  rw [← hd,he]
  exact ⟨rfl,rfl⟩

end LJ.Exp.Labels
