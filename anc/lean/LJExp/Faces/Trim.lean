import LJExp.Faces.Gap
import LJExp.Labels.Delete

/-!
# The marked deletion in the reward argument

`X` chooses the deleted labels. The stars, the strain and `J` are
evaluated at the mean `Y`. We compare the very same physical faces
before and after deletion, allowing different choices of first neighbour.
-/

open Function Set
open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag Bits Parameters AtMean border near Kept restrictTo kCount lCount strain)

variable {ι : Type} [Fintype ι] {K : ι → Prop} {ℓ τ t q R ε C B L : ℝ} {w : Bits}
  {X Y : ι → Plane}

def passing (ℓ q : ℝ) (Y : ι → Plane) :=
  Finset.univ.filter fun i => Local.Hexagonal q (Gen.resc ℓ Y) i

lemma passing_eq_good (ha : 0 < ℓ) (hq : q ≤ 1/50) (hy : Injective Y) :
    passing ℓ q Y = good ℓ q Y := by
  ext i
  simp [passing,good,Labels.hexagonal_iff ha hq hy]

def fullJ (ℓ q : ℝ) (Y : ι → Plane) := J ℓ Y (passing ℓ q Y)

def freeArea (ℓ q : ℝ) (K : ι → Prop) (Y : ι → Plane) :=
  normalized ℓ Y (free K) (select ℓ q Y)

/-- `𝒜_F(Y')` with the deletions chosen at the original sample. -/
def trimmedArea (ℓ t q : ℝ) (K : ι → Prop) (X Y : ι → Plane) :=
  freeArea ℓ q (fun i : Kept t (Gen.resc ℓ X) => K i.1) (restrictTo t (Gen.resc ℓ X) Y)

lemma passing_fans (ℓ q : ℝ) (Y : ι → Plane) :
    FansOn ℓ q Y (passing ℓ q Y) (select ℓ q Y) :=
  select_on fun _ hi => (Finset.mem_filter.mp hi).2

lemma fullJ_le (ha : 0 < ℓ) (hq : q ≤ 1/50) (hL : 0 ≤ L) (hy : Labels.Square 1 L Y) :
    fullJ ℓ q Y ≤ (√3/2 * ℓ^2)⁻¹ * L^2 :=
  J_square ha hq (passing_fans _ _ _) hL hy

variable (h : Parameters τ t q R ε)
  (hm : AtMean K τ t q R ε C B w (Gen.resc ℓ X) (Gen.resc ℓ Y))

include h hm

lemma free_clean : ∀ i, ¬ K i → Local.Hexagonal q (Gen.resc ℓ Y) i :=
  fun i hi => hm.clean i (Labels.center_near hi (by linarith [h.radius]))

lemma full_gap (ha : 0 < ℓ) :
    0 ≤ fullJ ℓ q Y - freeArea ℓ q K Y ∧
    fullJ ℓ q Y - freeArea ℓ q K Y ≤ 2 * kCount K := by
  let G := passing ℓ q Y
  let ν := select ℓ q Y
  have hg : FansOn ℓ q Y G ν := passing_fans _ _ _
  have hf : free K ⊆ G := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,free_clean h hm i (Finset.mem_filter.mp hi).2⟩
  have hn : ∀ i ∈ free K, ∀ b, ν i b ∈ G := by
    intro i hi b
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.clean _ ?_⟩
    refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
    exact ((hg i (hf hi)).norm_le h.test b).trans
      (mul_le_mul_of_nonneg_right (by linarith [h.radius]) aLJ_pos.le)
  have h1 := J_gap ha h.test hg hf hn
  rw [fixed_card] at h1
  exact h1

/-- Exact cancellation of deletion for any sum of free corner observables. -/
theorem trim_sum (hk : K = border τ R (Gen.resc ℓ X))
    (g : Plane → Plane → Plane → ℝ) :
    let Z := restrictTo t (Gen.resc ℓ X) Y
    let K' := fun i : Kept t (Gen.resc ℓ X) => K i.1
    let μ := select ℓ q Z
    let ν := select ℓ q Y
    (∑ i ∈ free K', ∑ b, g (Z i) (Z (μ i b)) (Z (μ i (b+1)))) =
      ∑ i ∈ free K, ∑ b, g (Y i) (Y (ν i b)) (Y (ν i (b+1))) := by
  intro Z K' μ ν
  have hn (i) (hi : i ∈ free K') : near (Gen.resc ℓ Y) K (R/3) i.1 :=
    Labels.center_near (K := K) (i := i.1) (d := R/3) (Finset.mem_filter.mp hi).2
      (by linarith [h.radius])
  have hμ : FansOn ℓ q Z (free K') μ :=
    select_on fun i hi => hm.trim_clean h hk i (hn i hi)
  have hν : FansOn ℓ q Y (free K) ν :=
    select_on fun i hi => free_clean h hm i (Finset.mem_filter.mp hi).2
  have hmem (i) (hi : i ∈ free K') : i.1 ∈ free K :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  refine Finset.sum_bij (fun i _ => i.1) hmem (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j,Labels.free_kept h hk hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩, rfl⟩
  intro i hi
  obtain ⟨v,hv,he⟩ := hm.trim_star h hk i (hn i hi) (hν i.1 (hmem i hi))
  have hv' : Local.HexAt q (Gen.resc ℓ Z) i v := hv
  choose σ hσ using Labels.match_corner hv' (hμ i hi) h.test
  have hin : Injective σ := by
    intro b d e
    exact (Labels.relax (hμ i hi) h.test).injective'
      ((hσ b).1.trans ((congrArg v e).trans (hσ d).1.symm))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hin)
  rw [← Equiv.sum_comp e (fun b => g (Y i.1) (Y (ν i.1 b)) (Y (ν i.1 (b+1))))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(hσ b).1,(hσ b).2]
  change g (Y i.1) (Y (v (σ b)).1) (Y (v (σ b+1)).1) = _
  rw [he,he]; rfl

theorem trim_eq (hk : K = border τ R (Gen.resc ℓ X)) :
    trimmedArea ℓ t q K X Y = freeArea ℓ q K Y := by
  unfold trimmedArea freeArea normalized occupied
  rw [trim_sum h hm hk area]

/-- The geometric and strain estimates in the reward proof immediately
after deletion. No claim about the centred vibrational integral is needed. -/
theorem trimmed_comparison (ha : 0 < ℓ) (hk : K = border τ R (Gen.resc ℓ X))
    (hL : 0 ≤ L) (hy : Labels.Square 1 L Y) :
    let A := trimmedArea ℓ t q K X Y
    let Z := restrictTo t (Gen.resc ℓ X) Y
    let k := (kCount K : ℝ)
    0 ≤ fullJ ℓ q Y - A ∧ fullJ ℓ q Y - A ≤ 2 * k ∧
    fullJ ℓ q Y ≤ (√3/2 * ℓ^2)⁻¹ * L^2 ∧ A ≤ (√3/2 * ℓ^2)⁻¹ * L^2 ∧
    |A - lCount K - (1/3) * radial ℓ Y (free K) (select ℓ q Y)| ≤
      strain q (Gen.resc ℓ Y) + k/20 ∧
    strain q (Gen.resc ℓ Z) ≤ strain q (Gen.resc ℓ Y) +
      39*q^2 * Labels.failures t (Gen.resc ℓ X) := by
  dsimp only
  rw [trim_eq h hm hk]
  obtain ⟨h1,h2⟩ := full_gap h hm ha
  obtain ⟨h3,h4⟩ := free_area ha h.test K (free_clean h hm) hL hy
  have hs := Labels.trim_strain h hm.forward
  refine ⟨h1,h2,fullJ_le ha h.test hL hy,h3,h4,?_⟩
  exact hs

end LJ.Exp.Faces
