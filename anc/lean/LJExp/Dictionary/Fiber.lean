import LJExp.Dictionary.Setup
import LJExp.Dictionary.Kraft

/-! # One actual labelled class in `Comparison.split` coordinates -/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {d : Box} {p : Geometry}

def LowExcess (d : Box) (x : Fin N → Plane) :=
  d.β * Gen.excess d.m d.n ((d.a/d.ℓ) • x) ≤ d.A*d.L^2

def InSector (d : Box) (x : Fin N → Plane) := d.unrestricted = true ∨ LowExcess d x

def Admissible (d : Box) (x : Fin N → Plane) :=
  Injective x ∧ (∀ i, x i ∈ Local.square 0 d.L) ∧ InSector d x

lemma energy_measurable (h : Regime d) :
    Measurable (Gen.energy d.m d.n (N := N)) := by
  rw [← funext (Low.HF_energy h.hn h.hm (N := N))]
  exact Low.measurable_HF _ _

lemma admissible_borel (h : Regime d) :
    MeasurableSet {x : Fin N → Plane | Admissible d x} := by
  have hi : MeasurableSet {x : Fin N → Plane | Injective x} := by
    have e : {x : Fin N → Plane | Injective x} =
        ⋂ i, ⋂ j, {x | x i = x j → i = j} := by
      ext x; simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun hx _ _ e => hx e, fun hx _ _ e => hx _ _ e⟩
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij,imp_false]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  have hm : Measurable (fun x : Fin N → Plane => (d.a/d.ℓ) • x) :=
    (measurable_const (a := d.a/d.ℓ)).smul measurable_id
  have hs : MeasurableSet {x : Fin N → Plane | LowExcess d x} :=
    measurableSet_le ((((energy_measurable h).comp hm).sub measurable_const).const_mul d.β)
      measurable_const
  exact hi.inter ((Low.measurableSet_pi (measurableSet_square 0 d.L)).inter
    ((MeasurableSet.const _).union hs))

lemma Admissible.reorder {x : Fin N → Plane} (hx : Admissible d x) (h : Regime d)
    (σ : Equiv.Perm (Fin N)) : Admissible d (Comparison.reorder σ x) := by
  refine ⟨hx.1.comp σ.injective,fun i => hx.2.1 (σ i),?_⟩
  rcases hx.2.2 with he | he
  · exact Or.inl he
  right
  change d.β * (Gen.energy _ _ (Comparison.reorder σ ((d.a/d.ℓ) • x)) - _) ≤ _
  rw [Comparison.energy_perm h.hn h.hm]
  exact he

lemma norm_square {x : Plane} {L : ℝ} (hx : x ∈ Local.square 0 L) (hl : 0 ≤ L) : ‖x‖ ≤ 2*L := by
  have h (i : Fin 2) : x i ^ 2 ≤ L^2 := by
    have hi := hx i
    simp only [PiLp.zero_apply,zero_add] at hi
    exact pow_le_pow_left₀ hi.1 hi.2.le _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_coord]; linarith [h 0,h 1,sq_nonneg L]

structure Fiber (N : ℕ) where
  s : Finset (Fin N)
  a : s → Plane
  w : Words (fixed s)

namespace Fiber
variable (c : Fiber N)

abbrev I := Comparison.Free c.s
abbrev Space := c.I → Plane
def l := Fintype.card c.I
def k := c.s.card
def X (z : c.Space) := (Comparison.split c.s).symm (c.a,z)
def sites (d : Box) (p : Geometry) : Set c.Space :=
  {z | Admissible d (c.X z) ∧ Physical d p c.s c.w.val (c.X z)}

def T : c.Space →L[ℝ] (Fin N → Plane) :=
  ContinuousLinearMap.pi fun i => if hi : i ∈ c.s then 0 else
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.I => Plane) ⟨i,hi⟩

lemma X_apply (z : c.Space) (i : Fin N) :
    c.X z i = if hi : i ∈ c.s then c.a ⟨i,hi⟩ else z ⟨i,hi⟩ := by
  rw [X,Comparison.split,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

lemma X_fixed (z : c.Space) (i : c.s) : c.X z i = c.a i := by
  rw [X_apply,dite_eq_left i.2]

lemma X_free (z : c.Space) (i : c.I) : c.X z i = z i := by
  rw [X_apply,dite_eq_right i.2]

lemma X_same (x z : c.Space) : Labels.Same (fixed c.s) (c.X x) (c.X z) := by
  intro i hi; rw [X_apply,X_apply,dite_eq_left hi,dite_eq_left hi]

lemma T_apply (v : c.Space) (i : Fin N) :
    c.T v i = if hi : i ∈ c.s then 0 else v ⟨i,hi⟩ := by
  rw [T,ContinuousLinearMap.pi_apply]
  split <;> rfl

lemma X_add (x z : c.Space) : c.X x + c.T (z-x) = c.X z := by
  funext i
  rw [Pi.add_apply,X_apply,T_apply,X_apply]
  split
  · exact add_zero _
  · rw [Pi.sub_apply,add_sub_cancel]

lemma X_affine (z : c.Space) : c.X z = c.X 0 + c.T z := by
  simpa only [sub_zero] using (c.X_add 0 z).symm

lemma X_measurable : Measurable c.X :=
  (Comparison.split c.s).symm.measurable.comp (measurable_const.prodMk measurable_id)

lemma sites_borel (h : Regime d) (p : Geometry) : MeasurableSet (c.sites d p) :=
  c.X_measurable ((admissible_borel h).inter (Labels.physical_borel _ _ _ _ _ _ _))

lemma sites_bounded (h : Regime d) (p : Geometry) : Bornology.IsBounded (c.sites d p) := by
  have hl := zero_le_one.trans h.side
  refine isBounded_iff_forall_norm_le.mpr ⟨2*d.L,fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  rw [← c.X_free z i]
  exact norm_square (hz.1.2.1 i) hl

lemma physical_bounded (h : Regime d) {x : c.Space} (hx : x ∈ c.sites d p) :
    Labels.Bounded 2 d.L (c.X x) := by
  refine ⟨0,fun i => ?_⟩
  rw [sub_zero]
  exact norm_square (hx.1.2.1 _) (zero_le_one.trans h.side)

lemma relative (h : Regime d) {x z : c.Space} (hx : x ∈ c.sites d p) (hz : z ∈ c.sites d p) :
    Labels.Relative p.δ (c.X x) (c.X z) :=
  Labels.Physical.relative hx.2 hz.2 p.ok h.spacing (c.X_same _ _)

lemma counts : c.k + c.l = N := by
  have h := Labels.counts (fixed c.s)
  rw [k_eq,Fintype.card_fin] at h
  have e : Labels.lCount (fixed c.s) = c.l := by
    unfold Labels.lCount l
    congr 1
    exact Subsingleton.elim _ _
  rwa [e] at h

end Fiber
end LJ.Exp.Dictionary
