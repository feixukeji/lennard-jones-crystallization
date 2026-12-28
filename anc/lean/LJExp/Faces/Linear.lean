import LJExp.Faces.Incidence

/-!
# Area to first order in the directed stretches

This is the geometric identity `eq:arealinear`. The error is at most the
twelve-error strain plus `2 q / 9` per edge leaving `F`. In particular
it is at most `strain + k / 20`, with `k` the number of fixed labels.
-/

open Function Set
open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag strain)

variable {ι : Type} {x : ι → Plane} {ν μ : Fan ι} {F : Finset ι} {ℓ q : ℝ}

def radial (ℓ : ℝ) (x : ι → Plane) (F : Finset ι) (ν : Fan ι) :=
  ∑ i ∈ F, ∑ b : Fin 6, (‖x (ν i b) - x i‖ / ℓ - 1)

/-- The numbering of neighbours may be chosen independently at each site. -/
lemma sum_independent (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) (h' : FansOn ℓ q x F μ)
    (g : ι → ι → ι → ℝ) :
    ∑ i ∈ F, ∑ b, g i (ν i b) (ν i (b+1)) =
      ∑ i ∈ F, ∑ b, g i (μ i b) (μ i (b+1)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  choose σ hσ using Labels.match_corner (h' i hi) (h i hi) hq
  have hin : Injective σ := by
    intro b d he
    exact (Labels.relax (h i hi) hq).injective'
      ((hσ b).1.trans ((congrArg (μ i) he).trans (hσ d).1.symm))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hin)
  rw [← Equiv.sum_comp e (fun b => g i (μ i b) (μ i (b+1)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(hσ b).1,(hσ b).2]; rfl

lemma independent (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) (h' : FansOn ℓ q x F μ) :
    occupied x F ν = occupied x F μ ∧ radial ℓ x F ν = radial ℓ x F μ :=
  ⟨congrArg (· / 3) (sum_independent hq h h' (fun i j k => area (x i) (x j) (x k))),
    sum_independent hq h h' (fun i j _ => ‖x j - x i‖ / ℓ - 1)⟩

variable [Fintype ι]

theorem area_linear_edges (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) :
    |normalized ℓ x F ν - F.card - radial ℓ x F ν / 3| ≤
      strain q (Gen.resc ℓ x) + 2 * (external F ν).card * q / 9 := by
  have h1 := linear_with_rims ha hq h
  have h2 := rim_to_spokes ha hq h
  rw [flags, Finset.sum_product, Finset.sum_product] at h2
  change |normalized ℓ x F ν - F.card - (∑ i ∈ F, ∑ b, spoke ℓ x ν (i,b)) / 3| ≤ _
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

/-- The first-order formula with `D = strain q (Gen.resc ℓ x)` and `k = #Fᶜ`.
It needs neither a triangulation nor a lower bound on the distance to bad sites. -/
theorem area_linear (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) :
    |normalized ℓ x F ν - F.card -
      (1/3) * ∑ i ∈ F, ∑ b : Fin 6, (‖x (ν i b) - x i‖ / ℓ - 1)| ≤
      strain q (Gen.resc ℓ x) + (Fᶜ.card : ℝ) / 20 := by
  rw [one_div, inv_mul_eq_div]
  refine (area_linear_edges ha hq h).trans (add_le_add le_rfl ?_)
  linarith only [external_le hq h, mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α := ℝ) (external F ν).card), Nat.cast_nonneg (α := ℝ) Fᶜ.card]

/-- Conversion from the radial coefficient `-ℓ f'/6` to the area
coefficient `-s_t`, where `s_t = ℓ f'/2`. -/
theorem radial_coefficient (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) (f' : ℝ) :
    |-(ℓ*f'/6) * radial ℓ x F ν - (-(ℓ*f'/2)) * (normalized ℓ x F ν - F.card)| ≤
      |ℓ*f'/2| * (strain q (Gen.resc ℓ x) + (Fᶜ.card : ℝ)/20) := by
  have h1 := area_linear ha hq h
  change |normalized ℓ x F ν - F.card - (1/3) * radial ℓ x F ν| ≤ _ at h1
  rw [show -(ℓ*f'/6) * radial ℓ x F ν - (-(ℓ*f'/2)) * (normalized ℓ x F ν - F.card) =
    ℓ*f'/2 * (normalized ℓ x F ν - F.card - (1/3) * radial ℓ x F ν) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- An input to the upper comparison with an arbitrary nonnegative
coefficient. The area and radial terms have the same prescribed sign. -/
theorem radial_upper (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν)
    {L s : ℝ} (hL : 0 ≤ L) (hx : Labels.Square 1 L x) (hs : 0 ≤ s) :
    s * (F.card + radial ℓ x F ν / 3) ≤
      s * ((√3/2 * ℓ^2)⁻¹ * L^2) + s * (strain q (Gen.resc ℓ x) + (Fᶜ.card : ℝ)/20) := by
  have h1 := area_linear ha hq h
  change |normalized ℓ x F ν - F.card - (1/3) * radial ℓ x F ν| ≤ _ at h1
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp h1).1,normalized_square ha hq h hL hx]) hs

def free (K : ι → Prop) : Finset ι := Finset.univ.filter fun i => ¬K i

lemma free_card (K : ι → Prop) : (free K).card = Labels.lCount K := by
  rw [Labels.lCount, Fintype.card_subtype]; rfl

lemma fixed_card (K : ι → Prop) : (free K)ᶜ.card = Labels.kCount K := by
  rw [Finset.card_compl, free_card, ← Labels.counts K, Nat.add_sub_cancel]

/-- Input in the notation of `Labels`: knowing the free sites are clean
is sufficient. In particular the `clean` conclusion of `AtMean` suffices. -/
theorem free_area (ha : 0 < ℓ) (hq : q ≤ 1/50) (K : ι → Prop)
    (hg : ∀ i, ¬ K i → Local.Hexagonal q (Gen.resc ℓ x) i)
    {L : ℝ} (hL : 0 ≤ L) (hx : Labels.Square 1 L x) :
    let ν := select ℓ q x
    let A := normalized ℓ x (free K) ν
    A ≤ (√3/2 * ℓ^2)⁻¹ * L^2 ∧
    |A - Labels.lCount K - (1/3) * radial ℓ x (free K) ν| ≤
      strain q (Gen.resc ℓ x) + (Labels.kCount K : ℝ)/20 := by
  have h : FansOn ℓ q x (free K) (select ℓ q x) :=
    select_on fun i hi => hg i (Finset.mem_filter.mp hi).2
  have h1 := area_linear ha hq h
  rw [free_card,fixed_card] at h1
  exact ⟨normalized_square ha hq h hL hx,h1⟩

end LJ.Exp.Faces
