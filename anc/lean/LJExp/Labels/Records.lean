import LJExp.Labels.Strain
import LJExp.Labels.Persist

/-! # Omitting all return records based at failed centres

There can be arbitrarily many failures even in a bounded square. Their
flags are isolated by construction, so they need only two mark bits.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop}

abbrev Marks (K : ι → Prop) := Subtype K → Bool × Bool
abbrev Passing (m : Marks K) := {i : Subtype K // (m i).1 = false}

def marks (K : ι → Prop) (τ t : ℝ) (x : ι → Plane) : Marks K :=
  fun i => (decide (¬ Hexagonal τ x i.1),decide (¬ Hexagonal t x i.1))

def Isolated (m : Marks K) (g : Mesh K) :=
  ∀ i : Subtype K, (m i).1 = true → ∀ k, g.f (i.1,k) = (i.1,k)

variable [Fintype ι] {m : Marks K} {g g' : Mesh K} {τ t ε R : ℝ} {x : ι → Plane}

abbrev Fields (ι : Type) [Fintype ι] :=
  (Clock (Flag ι) × Flag ι) × (Clock (Flag ι) × Clock (Flag ι) × Flag ι)

abbrev Records (m : Marks K) := Passing m → Fin 6 → Fields ι
abbrev Packet (K : ι → Prop) := Σ m : Marks K, Records m × Script K

def records (m : Marks K) (g : Mesh K) : Records m := fun i k => g.key ⟨(i.1.1,k),i.1.2⟩

lemma recover_key (h : records m g = records m g') (hg : Isolated m g) (hg' : Isolated m g') :
    g.key = g'.key := by
  funext ⟨⟨i,k⟩,hi⟩
  let a : Subtype K := ⟨i,hi⟩
  by_cases he : (m a).1 = false
  · exact congrFun (congrFun h ⟨a,he⟩) k
  have e := Bool.eq_true_of_not_eq_false he
  have hh (f : Mesh K) (hf : Isolated m f) : f.flat.H (i,k) = (i,k+3) := by
    change turn 3 (f.f (i,k)) = _
    rw [hf a e]; rfl
  have hv (f : Mesh K) (hf : Isolated m f) : f.flat.V (i,k) = (i,k+1+2) := by
    change turn 2 (f.f (i,k+1)) = _
    rw [hf a e]; rfl
  change (g.flat.addr (g.flat.H (i,k)),g.flat.name (g.flat.V (i,k))) =
    (g'.flat.addr (g'.flat.H (i,k)),g'.flat.name (g'.flat.V (i,k)))
  rw [hh g hg,hh g' hg',hv g hg,hv g' hg']
  have hd : anchored K (i,k+3) := hi
  exact Prod.ext ((Flat.name_on (g.flat.marked_of hd) (g'.flat.marked_of hd)).mp
    (Flat.fixed _ _ hd)) (Flat.fixed _ _ (show anchored K (i,k+1+2) from hi))

def lookup (m : Marks K) (d : Records m) : Option (Mesh K) :=
  if h : ∃ g, records m g = d ∧ Isolated m g then some h.choose else none

lemma lookup_self (hg : Isolated m g) :
    ∃ g', lookup m (records m g) = some g' ∧ g'.key = g.key := by
  have h : ∃ g', records m g' = records m g ∧ Isolated m g' := ⟨g,rfl,hg⟩
  exact ⟨h.choose,by rw [lookup,dite_eq_left h],
    recover_key h.choose_spec.1 h.choose_spec.2 hg⟩

def Accept (τ t R ε : ℝ) (p : Packet K) (x : ι → Plane) :=
  K = border τ R x ∧ p.1 = marks K τ t x ∧
  ∃ g, lookup p.1 p.2.1 = some g ∧ Fits K g.f τ x ∧ Run g (threshold ε) p.2.2 x

omit [Fintype ι] in
lemma hex_perm (σ : Equiv.Perm ι) (i : ι) :
    Hexagonal τ (x ∘ σ) i ↔ Hexagonal τ x (σ i) := by
  constructor
  · rintro ⟨ν,h⟩
    exact ⟨_,h.map σ σ.bijective (by intro _ _; rfl)⟩
  · rintro ⟨ν,h⟩
    have he := h.map (y' := x ∘ σ) σ.symm σ.symm.bijective (by intro _ _; simp)
    rw [σ.symm_apply_apply] at he
    exact ⟨_,he⟩

omit [Fintype ι] in
lemma perm_border (hk : K = border τ R x) {σ : Equiv.Perm ι} (hσ : Fixes K σ) :
    K = border τ R (x ∘ σ) := by
  funext i
  apply propext
  rw [← hσ.iff i,hk]
  constructor
  · rintro ⟨j,hj,hd⟩
    refine ⟨σ.symm j,?_,by simpa using hd⟩
    rwa [hex_perm,σ.apply_symm_apply]
  · rintro ⟨j,hj,hd⟩
    exact ⟨σ j,mt (hex_perm σ j).mpr hj,hd⟩

omit [Fintype ι] in
lemma perm_marks {σ : Equiv.Perm ι} (hσ : Fixes K σ) :
    marks K τ t (x ∘ σ) = marks K τ t x := by
  funext i
  simp only [marks,hex_perm,hσ i.1 i.2]

theorem cover (ht : τ ≤ 1/50) (hR : 4 ≤ R) (he : 0 < ε) (hk : K = border τ R x) (t : ℝ) :
    ∃ p : Packet K, ∃ σ : Equiv.Perm ι, Fixes K σ ∧ Accept τ t R ε p (x ∘ σ) := by
  obtain ⟨s⟩ : Nonempty (Stars K τ x) := hk.symm ▸ stars_of_border ht hR x
  let m := marks K τ t x
  have iso : Isolated m s.mesh := by
    intro i hi k
    have hn : ¬Hexagonal τ x i.1 := of_decide_eq_true hi
    have hu : ¬∃ v, s.Paired (i.1,k) v := fun ⟨_,h⟩ => hn ⟨_,h.1⟩
    change s.flip (i.1,k) = _
    rw [Stars.flip,dite_eq_right hu]
  obtain ⟨g,hg,hk'⟩ := lookup_self iso
  obtain ⟨σ,hs,hf⟩ := Mesh.relabel hk' s.fits
  obtain ⟨w,hw⟩ := run_exists g (threshold_pos he) (x ∘ σ)
  exact ⟨⟨m,records m s.mesh,w⟩,σ,hs,perm_border hk hs,(perm_marks hs).symm,g,hg,hf,hw⟩

lemma Accept.relative {p : Packet K} {y : ι → Plane} (hx : Accept τ t R ε p x)
    (hy : Accept τ t R ε p y) (ht : τ ≤ 1/50) (he : 0 < ε) (hf : ∀ i, K i → y i = x i) :
    Relative ε x y := by
  obtain ⟨g,hg,ha,hb⟩ := hx.2.2
  obtain ⟨g',hg',_,hc⟩ := hy.2.2
  obtain rfl := Option.some.inj (hg'.symm.trans hg)
  apply Labels.relative ht ha he.le hf
  intro i hi k
  exact (run_edge hb hc hf (i,k) hi).trans (by unfold threshold; linarith)

lemma Accept.unique {p : Packet K} (hx : Accept τ t R ε p x)
    (ht : τ ≤ 1/50) (he : 0 < ε) (he' : ε ≤ 1/4)
    {σ : Equiv.Perm ι} (hs : Fixes K σ) (hy : Accept τ t R ε p (x ∘ σ)) : σ = Equiv.refl _ := by
  obtain ⟨g,_,ha,_⟩ := hx.2.2
  exact perm_unique ht ha he' hs (hx.relative hy ht he fun i hi => congrArg x (hs i hi))

end LJ.Exp.Labels
