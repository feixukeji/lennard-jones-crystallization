import LJExp.Finite.Exact.Field

/-! # Replacing the entire frozen product by a single free square -/

open MeasureTheory Filter Set
open scoped Classical ENNReal Real
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site im cI)
open Dictionary
open Pinned (ee ee_mono)

variable {m n t β u a M D C θ μ τ : ℝ} {Λ : Set Plane} {S : Finset Site}

def copies (ℓ u : ℝ) (S : Finset Site) := ⌊S.card*(√3/2*ℓ^2)/u^2⌋₊

lemma copies_area (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hu : 0 < u) (S : Finset Site) :
    copies (ell m n t) u S * (rT m n t * u^2) ≤ S.card := by
  have hl := ell_pos hn hm ht
  rw [rT,← mul_assoc,mul_right_comm,mul_inv_le_iff₀ (by positivity)]
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

lemma ee_pow (x : ℝ) (k : ℕ) : ee x ^ k = ee (k*x) := by
  rw [ee,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]; rfl

theorem frozen_product (hn : 2 < n) (hm : n < m) (ha : 0 < a) (M : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {t : ℝ}, 1 ≤ t → a ≤ ell m n t → ∀ {S : Finset Site} {Λ : Set Plane},
    MeasurableSet Λ → Local.FrozenBox (ell m n t) S Λ →
    ∀ {u β θ μ : ℝ}, 1 ≤ u → 1 ≤ β → 0 ≤ θ → θ ≤ 1 → μ ≤ β*M → ∀ τ : ℝ,
      let ℓ := ell m n t
      let W := localWeight m n β ℓ τ θ (μ-β*(D*bn n u)) (frozenSites ℓ S) (frozenPotential m n ℓ S)
      cutProduct Λ u W ≤ ee (C*β*u^2*bdry S) *
        (max 1 (squareSum (canonical m n β t u) τ θ μ)) ^ copies ℓ u S := by
  obtain ⟨A,D,hA,hD,hf⟩ := field_bounds hn hm ha
  obtain ⟨C,hC,hw⟩ := rim_weight hn hm A M
  have ha' := Gen.spacing_pos hn hm
  refine ⟨C*π*(20+21*Gen.spacing m n)^2,D,by positivity,hD,?_⟩
  intro t ht hℓ S Λ hΛm hΛ u β θ μ hu hb hθ hθ' hμ τ ℓ W
  have hl := ha.trans_le hℓ
  have hle := ell_le hn hm ht
  have hu' := zero_lt_one.trans_le hu
  have hb' := zero_lt_one.trans_le hb
  have hB : Bornology.IsBounded Λ := (Low.voronoiUnion_bounded hl S).subset
    fun _ hx => (Low.mem_voronoiUnion S).mpr (hΛ.2 _ hx)
  refine iSup_le fun s => iSup_le fun _ => ?_
  obtain ⟨J,hJ⟩ := (grid_finite hu' hB s).exists_finset_coe
  have hcov : ∀ x ∈ Λ, grid u s x ∈ J := fun x hx => show grid u s x ∈ (J : Set Site) by
    rw [hJ]; exact mem_image_of_mem _ hx
  refine iInf_le_of_le J (iInf_le_of_le hcov ?_)
  let I := J.filter (clear ℓ u s S)
  let B := J.filter (fun j => ¬clear ℓ u s S j)
  let f := fun j => cI (tile Λ u s j) W
  let Z := max 1 (squareSum (canonical m n β t u) τ θ μ)
  have h₁ : ∏ j ∈ I, f j ≤ Z ^ copies ℓ u S := by
    have hc : I.card ≤ copies ℓ u S := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
      (clear_area hl hu fun _ hj => (Finset.mem_filter.mp hj).2))
    refine le_trans (Finset.prod_le_pow_card I f Z ?_) (pow_le_pow_right₀ (le_max_left _ _) hc)
    intro j hj
    refine (clear_weight hl hu hb' hθ hΛm (Finset.mem_filter.mp hj).2
      (fun x => (hf ℓ hℓ S x).2 u hu)).trans ?_
    exact le_trans (free_tile (canonical m n β t u) hn hm hl hu' τ θ μ j) (le_max_right _ _)
  have h₂ : (B.card:ℝ)*u^2 ≤ π*(20+21*Gen.spacing m n)^2*u^2*bdry S := by
    refine rim_area hl hle hu hΛ (s := s) fun j hj => ?_
    rw [← hJ]
    exact Finset.mem_filter.mp hj
  have hμ' : μ-β*(D*bn n u) ≤ β*M :=
    (sub_le_self _ (mul_pos hb' (mul_pos hD (bn_pos n hu))).le).trans hμ
  have h₃ := Finset.prod_le_pow_card B f _ (fun j _ =>
    hw hu hb hθ hθ' hμ' (τ := τ) (fun x => (hf ℓ hℓ S x).1) hΛm s j)
  rw [ee_pow] at h₃
  have he : ∏ j ∈ J, f j = (∏ j ∈ B, f j) * ∏ j ∈ I, f j := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not J (clear ℓ u s S) f).symm
  change ∏ j ∈ J, f j ≤ _
  rw [he]
  refine (mul_le_mul' h₃ h₁).trans (mul_le_mul_left (ee_mono ?_) _)
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_pos hC hb').le]

end LJ.Exp.Finite.Exact
