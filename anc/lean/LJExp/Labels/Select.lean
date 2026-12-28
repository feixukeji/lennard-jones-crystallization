import LJExp.Labels.Records

/-! # A measurable partition into labelled classes

Minimise an injective natural-number index over the whole free orbit.
The first-return dictionary need not itself depend measurably on the
coordinates: testing a given record and permutation is Borel.
-/

open Function Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {τ t R ε : ℝ}
  {p : Packet K} {x : ι → Plane}

def index (K : ι → Prop) : Packet K ↪ ℕ := by
  let h := Countable.exists_injective_nat (Packet K)
  exact ⟨h.choose,h.choose_spec⟩

def Cell (τ t R ε : ℝ) (p : Packet K) (x : ι → Plane) :=
  Accept τ t R ε p x ∧
    ∀ p' : Packet K, ∀ σ : Equiv.Perm ι, Fixes K σ →
      Accept τ t R ε p' (x ∘ σ) → index K p ≤ index K p'

omit [Fintype ι] in
lemma fixes_comp {σ π : Equiv.Perm ι} (hs : Fixes K σ) (hp : Fixes K π) :
    Fixes K (σ.trans π) := fun i hi => by rw [Equiv.trans_apply,hs i hi,hp i hi]

omit [Fintype ι] in
lemma fixes_inv {σ : Equiv.Perm ι} (hs : Fixes K σ) : Fixes K σ.symm :=
  fun i hi => σ.symm_apply_eq.mpr (hs i hi).symm

theorem cell_cover (ht : τ ≤ 1/50) (hR : 4 ≤ R) (he : 0 < ε) (hk : K = border τ R x)
    (t : ℝ) : ∃ p : Packet K, ∃ σ : Equiv.Perm ι, Fixes K σ ∧ Cell τ t R ε p (x ∘ σ) := by
  let ok (n : ℕ) := ∃ p : Packet K, ∃ σ : Equiv.Perm ι,
    Fixes K σ ∧ Accept τ t R ε p (x ∘ σ) ∧ index K p = n
  have h : ∃ n, ok n := by
    obtain ⟨p,σ,hs,hp⟩ := cover ht hR he hk t
    exact ⟨_,p,σ,hs,hp,rfl⟩
  obtain ⟨p,σ,hs,hp,hn⟩ := Nat.find_spec h
  refine ⟨p,σ,hs,hp,fun p' π hπ ha => ?_⟩
  rw [hn]
  exact Nat.find_min' h ⟨p',π.trans σ,fixes_comp hπ hs,ha,rfl⟩

theorem Cell.disjoint {p' : Packet K} {σ : Equiv.Perm ι} (hs : Fixes K σ)
    (ht : τ ≤ 1/50) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hx : Cell τ t R ε p x) (hy : Cell τ t R ε p' (x ∘ σ)) :
    p = p' ∧ σ = Equiv.refl _ := by
  have h1 := hx.2 p' σ hs hy.1
  have h2 := hy.2 p σ.symm (fixes_inv hs) (by
    rw [comp_assoc,show σ ∘ σ.symm = id by ext; simp,comp_id]; exact hx.1)
  obtain rfl := (index K).injective (le_antisymm h1 h2)
  exact ⟨rfl,hx.1.unique ht he he' hs hy.1⟩

theorem cell_unique {p' : Packet K} {σ π : Equiv.Perm ι}
    (ht : τ ≤ 1/50) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : Fixes K σ) (hx : Cell τ t R ε p (x ∘ σ))
    (hp : Fixes K π) (hy : Cell τ t R ε p' (x ∘ π)) : p = p' ∧ σ = π := by
  obtain ⟨h1,h2⟩ := hx.disjoint (p' := p') (fixes_comp hp (fixes_inv hs)) ht he he' (by
    rw [show (x ∘ σ) ∘ (π.trans σ.symm) = x ∘ π by funext i; simp]; exact hy)
  refine ⟨h1,?_⟩
  ext i
  have : σ.symm (π i) = i := DFunLike.congr_fun h2 i
  exact (σ.symm_apply_eq.mp this).symm

lemma hex_borel (τ : ℝ) (i : ι) (ν : Fin 6 → ι) :
    MeasurableSet {x : ι → Plane | Local.HexAt τ x i ν} := by
  have eq : {x : ι → Plane | Local.HexAt τ x i ν} =
      {_x : ι → Plane | ∀ k, ν k ≠ i} ∩
      {x | ∀ j, j ≠ i → ‖x j - x i‖ ≤ 13/10*aLJ → ∃ k, ν k = j} ∩
      {x | ∀ k, |‖x (ν k)-x i‖^2 - aLJ^2| ≤ τ*aLJ^2} ∩
      {x | ∀ k, |‖x (ν (k+1))-x (ν k)‖^2 - aLJ^2| ≤ τ*aLJ^2} ∩
      {x | ∀ k, 0 < cross (x (ν k)-x i) (x (ν (k+1))-x i)} := by
    ext x
    exact ⟨fun h => ⟨⟨⟨⟨h.ne,h.cover⟩,h.len⟩,h.side⟩,h.ccw⟩,
      fun h => ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩⟩
  rw [eq]
  refine ((((MeasurableSet.const _).inter ?_).inter ?_).inter ?_).inter ?_
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j = i
    · simp [h]
    by_cases h' : ∃ k, ν k = j
    · simp [h']
    simp only [h, ne_eq, not_false_eq_true, true_implies, h', imp_false, not_le]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (isOpen_lt continuous_const (by unfold cross; fun_prop)).measurableSet

lemma good_borel (τ : ℝ) (i : ι) : MeasurableSet {x : ι → Plane | Hexagonal τ x i} := by
  unfold Hexagonal
  rw [ofPred_exists]; exact MeasurableSet.iUnion (hex_borel τ i)

lemma border_borel (K : ι → Prop) (τ R : ℝ) :
    MeasurableSet {x : ι → Plane | K = border τ R x} := by
  simp only [funext_iff,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h : MeasurableSet {x : ι → Plane | border τ R x i} := by
    unfold border
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j => (good_borel τ j).compl.inter
      (measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm measurable_const)
  by_cases hi : K i
  · simpa [hi] using h
  · have hn : MeasurableSet {x : ι → Plane | ¬border τ R x i} := h.compl
    simpa [hi] using hn

lemma marks_borel (m : Marks K) (τ t : ℝ) :
    MeasurableSet {x : ι → Plane | m = marks K τ t x} := by
  simp only [funext_iff,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have aux (b : Bool) (s : ℝ) :
      MeasurableSet {x : ι → Plane | b = decide (¬ Hexagonal s x i.1)} := by
    cases b
    · simpa using good_borel s i.1
    · have hn : MeasurableSet {x : ι → Plane | ¬Hexagonal s x i.1} := (good_borel s i.1).compl
      simpa using hn
  simp only [marks,Prod.ext_iff]
  exact (aux (m i).1 τ).inter (aux (m i).2 t)

lemma accept_borel (τ t R ε : ℝ) (p : Packet K) :
    MeasurableSet {x | Accept τ t R ε p x} := by
  refine (border_borel K τ R).inter ((marks_borel p.1 τ t).inter ?_)
  change MeasurableSet {x | ∃ g, lookup p.1 p.2.1 = some g ∧ Fits K g.f τ x ∧
    Run g (threshold ε) p.2.2 x}
  cases lookup p.1 p.2.1 with
  | none => simp
  | some g =>
    simp only [Option.some.injEq,exists_eq_left']
    refine MeasurableSet.inter ?_ (run_borel g _ _)
    change MeasurableSet {x | ∀ i, active K g.f i → Local.HexAt τ x i (nb g.f i)}
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : active K g.f i
    · simpa only [h,true_implies] using hex_borel τ i (nb g.f i)
    · simp [h]

theorem cell_borel (τ t R ε : ℝ) (p : Packet K) :
    MeasurableSet {x | Cell τ t R ε p x} := by
  unfold Cell
  refine (accept_borel _ _ _ _ p).inter ?_
  change MeasurableSet {x | ∀ p' : Packet K, ∀ σ : Equiv.Perm ι, Fixes K σ →
    Accept τ t R ε p' (x ∘ σ) → index K p ≤ index K p'}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun p' => MeasurableSet.iInter fun σ => ?_
  by_cases hs : Fixes K σ
  · by_cases h : index K p ≤ index K p'
    · simp [h]
    have hm : Measurable (fun x : ι → Plane => x ∘ σ) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
    simp only [hs,h,imp_false]
    exact MeasurableSet.iInter fun _ => (hm (accept_borel τ t R ε p')).compl
  · simp [hs]

end LJ.Exp.Labels
