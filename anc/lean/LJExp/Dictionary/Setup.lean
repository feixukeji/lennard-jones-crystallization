import LJExp.Labels.Main
import LJExp.Comparison.Sum
import LJExp.Finite.Propagation

/-! # Geometry for the restricted integral

The symbol `t` in the comparison is the physical branch parameter.
The two failure marks of the dictionary have tolerances `τ` and `τ₀`.
Every defect counted in the reward is fixed. This holds uniformly in
the branch spacing; the neighbourhood in `Finite.parameters` is measured
after rescaling to spacing `aLJ`.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

structure Geometry where
  τ : ℝ
  τ₀ : ℝ
  q : ℝ
  r : ℝ
  δ : ℝ
  positive : 0 < τ
  ok : Labels.Parameters τ τ₀ q r δ

structure Box where
  m : ℝ
  n : ℝ
  β : ℝ
  t : ℝ
  L : ℝ
  A : ℝ
  unrestricted : Bool := false

/-- The canonical comparison at a prescribed density parameter `s`
includes all configurations. `A` is unused in this mode. -/
def canonical (m n β s L : ℝ) : Box :=
  { m, n, β, t := s, L, A := 0, unrestricted := true }

def restricted (m n β t L A : ℝ) : Box := { m, n, β, t, L, A }

def Box.a (d : Box) := Gen.spacing d.m d.n
def Box.ℓ (d : Box) := ell d.m d.n d.t
def Box.μ (d : Box) := muT d.m d.n d.t
def Box.weight (d : Box) (R ε θ : ℝ) :=
  Comparison.restrictedWeight d.m d.n d.β d.t R ε θ d.L d.A

structure Regime (d : Box) : Prop where
  hn : 2 < d.n
  hm : d.n < d.m
  hb : 0 < d.β
  ht : 1 < d.t
  side : 1 ≤ d.L

variable {d : Box} {p : Geometry} {κ R ε a : ℝ} {N : ℕ}

lemma Regime.spacing (h : Regime d) : 0 < d.ℓ :=
  ell_pos h.hn h.hm (zero_lt_one.trans h.ht)
lemma Regime.ground (h : Regime d) : 0 < d.a := Gen.spacing_pos h.hn h.hm

def Supports (p : Geometry) (a R ε : ℝ) : Prop :=
  ∀ {N : ℕ} (x : Fin N → Plane) (i : Fin N), ¬ Gen.Regular a R (min ε (a/4)) x i →
    Labels.border p.τ p.r (Gen.resc a x) i

structure Ready (p : Geometry) (a R ε κ : ℝ) : Prop where
  radius : 0 < R
  cutoff : p.δ/(1-p.δ) ≤ κ
  support : Supports p a R ε

/-- After the angular tolerance and the second mark have been chosen,
the displacement tolerance can be made arbitrarily small. One may then
increase the collar without limit and decrease `τ` without limit. -/
theorem choose_geometry (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) (hk : 0 < κ)
    {q τ₀ : ℝ} (hq : 0 < q) (hq' : q ≤ 1/50) (ht : 0 < τ₀) (ht' : τ₀ ≤ q) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ r₁ : ℝ, 10 ≤ r₁ ∧ ∀ r : ℝ, r₁ ≤ r →
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
      ∃ p : Geometry, p.q = q ∧ p.τ₀ = τ₀ ∧ p.δ = δ ∧ p.r = r ∧ p.τ = τ ∧ Ready p a R ε κ := by
  obtain ⟨u,s,hu,_,_,hp⟩ := Exp.Finite.parameters ha hR
    (lt_min hε (by positivity : 0 < a/4))
  refine ⟨min (1/100) (min (q/10) (κ/2)),by positivity,?_⟩
  intro δ hd hd'
  obtain ⟨h1,h2,h3⟩ := (show δ ≤ 1/100 ∧ δ ≤ q/10 ∧ δ ≤ κ/2 by
    simpa only [le_min_iff] using hd')
  have hc : δ/(1-δ) ≤ κ := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h1 hk.le]
  have ha' := aLJ_pos
  refine ⟨max 10 (s/aLJ),le_max_left _ _,?_⟩
  intro r hr
  have hs := (div_le_iff₀ ha').mp ((le_max_right _ _).trans hr)
  refine ⟨min u (min τ₀ (q/2)),by positivity,?_⟩
  intro τ hτ hτ'
  simp only [le_min_iff] at hτ'
  let p : Geometry := ⟨τ,τ₀,q,r,δ,hτ,hτ'.2.1,ht'.trans hq',by linarith [hτ'.2.2],
    hq',(le_max_left _ _).trans hr,hd,h1⟩
  refine ⟨p,rfl,rfl,rfl,rfl,rfl,hR,hc,?_⟩
  intro N x i hi
  obtain ⟨j,hj,hij⟩ := hp x i hi
  exact ⟨j,fun ⟨ν,hν⟩ => hj ⟨ν,Labels.relax hν hτ'.1⟩,by rw [norm_sub_rev]; exact hij.trans hs⟩

theorem geometry_exists (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) (hk : 0 < κ)
    {q τ₀ δ₀ r₀ τmax : ℝ} (hq : 0 < q) (hq' : q ≤ 1/50) (ht : 0 < τ₀) (ht' : τ₀ ≤ q)
    (hd : 0 < δ₀) (hm : 0 < τmax) :
    ∃ p : Geometry, Ready p a R ε κ ∧ p.q = q ∧ p.τ₀ = τ₀ ∧ p.δ ≤ δ₀ ∧ r₀ ≤ p.r ∧ p.τ ≤ τmax := by
  obtain ⟨b,hb,h⟩ := choose_geometry ha hR hε hk hq hq' ht ht'
  obtain ⟨r,_,g⟩ := h _ (lt_min hb hd) (min_le_left _ _)
  obtain ⟨u,hu,f⟩ := g (max r r₀) (le_max_left _ _)
  obtain ⟨p,h1,h2,h3,h4,h5,hp⟩ := f _ (lt_min hu hm) (min_le_left _ _)
  exact ⟨p,hp,h1,h2,h3.trans_le (min_le_right _ _),(le_max_right _ _).trans_eq h4.symm,
    h5.trans_le (min_le_right _ _)⟩

abbrev fixed (s : Finset (Fin N)) : Fin N → Prop := fun i => i ∈ s

def Physical (d : Box) (p : Geometry) (s : Finset (Fin N)) (w : Labels.Bits)
    (x : Fin N → Plane) :=
  Labels.Physical (fixed s) d.ℓ p.τ p.τ₀ p.r p.δ w x

lemma k_eq (s : Finset (Fin N)) : Labels.kCount (fixed s) = s.card := by
  unfold Labels.kCount
  rw [Fintype.card_subtype]
  congr 1
  ext i; simp [fixed]

lemma rescale_twice (h : Regime d) (x : Fin N → Plane) :
    Gen.resc d.a ((d.a/d.ℓ) • x) = Gen.resc d.ℓ x := by
  have ha := h.ground
  have hl := h.spacing
  funext i
  simp only [Gen.resc,Pi.smul_apply,smul_smul]
  rw [show aLJ/d.a*(d.a/d.ℓ) = aLJ/d.ℓ by field_simp]

lemma defect_le_fixed (h : Regime d) (hp : Ready p d.a R ε κ)
    {s : Finset (Fin N)} {w : Labels.Bits} {x : Fin N → Plane} (hi : Injective x)
    (hx : Physical d p s w x) :
    (defectCount d.m d.n d.ℓ R ε (Local.square 0 d.L) (cf x)).toReal ≤ s.card := by
  have hk : fixed s = Labels.border p.τ p.r (Gen.resc d.ℓ x) := Labels.Labelled.border_eq hx
  refine (Comparison.cf_count h.ground h.spacing hp.radius hi).trans (Nat.cast_le.mpr ?_)
  have hs (i : Fin N) (hi : ¬ Gen.Regular d.a R (min ε (d.a/4)) ((d.a/d.ℓ) • x) i) : i ∈ s := by
    have h1 := hp.support _ i hi
    rw [rescale_twice h,← hk] at h1
    exact h1
  have he : Nat.card ↥s = s.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← he]
  exact Nat.card_le_card_of_injective
    (fun i => (⟨i.1,hs _ i.2⟩ : ↥s))
    (fun _ _ he => Subtype.ext (congrArg (fun i : ↥s => i.val) he))

end LJ.Exp.Dictionary
