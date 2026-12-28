import LJExp.Labels.Coding

/-! # Any probability law in a labelled class

Only one point of the class needs to be in the box for the length
estimate. Integrability follows from the relative estimate and the
presence of an anchor in every nonempty configuration.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {τ t q R ε C B : ℝ}
  {x y : ι → Plane} {w : Bits} {P : Measure (ι → Plane)} [IsProbabilityMeasure P]

def Same (K : ι → Prop) (x y : ι → Plane) := ∀ i, K i → y i = x i

lemma class_integrable (h : Parameters τ t q R ε) (hx : Labelled K τ t R ε w x)
    (hp : ∀ᵐ z ∂P, Labelled K τ t R ε w z ∧ Same K x z) : Integrable id P := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable (2*‖x‖) ?_
  apply hp.mono
  rintro z ⟨hz,hf⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2*‖x‖)).mpr
  intro i
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨j,hj⟩ := bad_exists h.tau x
  have hk : K j := by
    rw [hx.border_eq]; exact bad_fixed (by linarith [h.radius]) hj
  have he := hx.relative hz h hf j i
  rw [hf j hk,sub_self,sub_zero] at he
  have hu := norm_le_norm_add_norm_sub (x i) (z i)
  rw [norm_sub_rev (x i)] at hu
  change ‖z i‖ ≤ _
  linarith [norm_le_pi_norm x i,norm_le_pi_norm x j,norm_nonneg x,norm_sub_le (x i) (x j),
    mul_le_mul_of_nonneg_right h.upper (norm_nonneg (x i-x j))]

omit [Fintype ι] in
lemma fits_mean {g : Mesh K} (h : Parameters τ t q R ε) (hk : K = border τ R x)
    (hx : Fits K g.f τ x) (he : Relative ε x y) : Fits K g.f q y := by
  intro i hi
  apply near_persist hk h.radius h.tau h.upper h.tol h.test he _ (hx i hi)
  rcases hi with hi | ⟨j,k,hj,rfl⟩
  · exact center_near hi (by linarith [h.radius])
  · exact ⟨j,hj,((hx j (Or.inl hj)).norm_le h.tau k).trans
      (mul_le_mul_of_nonneg_right (by linarith [h.radius]) aLJ_pos.le)⟩

def failures (s : ℝ) (x : ι → Plane) := Nat.card {i // ¬ Hexagonal s x i}
def borderConst (R : ℝ) := 1+(1+2*(R*aLJ)/d0)^2

lemma failure_count {s : ℝ} (h : ∀ i, ¬ Hexagonal s x i → ¬ Hexagonal s y i) :
    failures s x ≤ failures s y :=
  Nat.card_le_card_of_injective (fun i : {j // ¬ Hexagonal s x j} =>
    (⟨i.1,h _ i.2⟩ : {j // ¬ Hexagonal s y j}))
    (fun _ _ he => Subtype.ext (congrArg (fun j : {j // ¬Hexagonal s y j} => j.val) he))

/-- The conclusions for one sample `x` and the mean `y` of its class. -/
structure AtMean (K : ι → Prop) (τ t q R ε C B : ℝ) (w : Bits) (x y : ι → Plane) : Prop where
  fixed : Same K x y
  forward : Relative ε x y
  backward : Relative (ε/(1-ε)) y x
  length : (w.length : ℝ) ≤ codeConst C ε * Real.log (2*B) * (kCount K + strain q y)
  stars : ∀ i, near x K (R/2) i → ∀ ν, Local.HexAt τ x i ν → Local.HexAt q y i ν
  clean : ∀ i, near y K (R/3) i → Hexagonal q y i
  failed : ∀ s, τ ≤ s → s ≤ 1/50 → ∀ i, ¬Hexagonal s x i → ¬Hexagonal s y i
  charge : (kCount K : ℝ) ≤ borderConst R * failures τ y
  marked : failures t x ≤ failures t y

theorem labelled_mean (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hx : Labelled K τ t R ε w x) (hb : Bounded C B x)
    (hp : ∀ᵐ z ∂P, Labelled K τ t R ε w z ∧ Same K x z) :
    AtMean K τ t q R ε C B w x (∫ z, z ∂P) := by
  let y := ∫ z, z ∂P
  have hk := hx.border_eq
  have hi := class_integrable h hx hp
  have hf : Same K x y := fun i hi' => fixed_mean hi (hp.mono fun _ hz => hz.2 i hi')
  have he : Relative ε x y := relative_mean hi (hp.mono fun _ hz => hx.relative hz.1 h hz.2)
  have fail (s) (hs : τ ≤ s) (hs' : s ≤ 1/50) (i) : ¬Hexagonal s x i → ¬Hexagonal s y i :=
    marked_failure hk h.radius hs hs' h.upper he hf
  refine ⟨hf,he,he.reverse h.pos.le (by linarith [h.upper]),?_,
    fun _ hn _ => near_persist hk h.radius h.tau h.upper h.tol h.test he hn,
    fun _ hn => near_mean hk h.radius h.tau h.upper h.tol h.test he hn,fail,?_,
    failure_count (fail _ h.small h.middle)⟩
  · obtain ⟨p,rfl,hp'⟩ := hx
    obtain ⟨g,hg,hfit,_⟩ := hp'.1.2.2
    have hr : ∀ᵐ z ∂P, Run g (threshold ε) p.2.2 z := by
      apply hp.mono
      intro z hz
      obtain ⟨g',hg',_,hr⟩ := (hz.1.same h (p := p) rfl).1.2.2
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      exact hr
    exact length_bound hp'.1 h.tau hB hC hb (strain_nonneg _ _)
      (mean_cost h.pos hi hr h.test (fits_mean h hk hfit he))
  · have b := border_card x h.tau (by linarith [h.radius] : 0 ≤ R)
    rw [← hk,Nat.card_eq_fintype_card] at b
    exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (failure_count (fail τ le_rfl h.tau)))
      (by positivity))

end LJ.Exp.Labels
