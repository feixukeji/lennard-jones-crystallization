import LJExp.Finite.Boundary
import LJLocal.VolGen

/-!
# From hexagon tests to the full defect test

These pointwise comparisons apply before taking the canonical mean. On the
torus the witness of a failed test need not be in the central copy. At a frozen
boundary only the hexagonal mobile centres require a separate packing estimate.
-/

namespace LJ.Exp.Finite

open Low (Site)
open Local (Hexagonal d0 d0_pos d0_le_iff)

variable {κ : Type} {N : ℕ} {a ℓ R ε τ r : ℝ}

/-- Number of failed hexagon tests on the specified mobile labels. -/
noncomputable def hexCount (τ : ℝ) (y : κ → Plane) (rep : Fin N → κ) : ℝ :=
  Nat.card {i : Fin N // ¬ Hexagonal τ y (rep i)}

lemma hexCount_nonneg (τ : ℝ) (y : κ → Plane) (rep : Fin N → κ) : 0 ≤ hexCount τ y rep :=
  Nat.cast_nonneg _

lemma parameters (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ r : ℝ, 0 < τ ∧ τ ≤ 1 / 50 ∧ 0 ≤ r ∧
    ∀ {κ : Type} (x : κ → Plane) (i : κ), ¬ Gen.Regular a R ε x i →
      ∃ j, ¬ Hexagonal τ (Gen.resc a x) j ∧ ‖Gen.resc a x j - Gen.resc a x i‖ ≤ r := by
  have ha' := aLJ_pos
  set R' := aLJ / a * R
  set ε' := min (aLJ / a * ε) (aLJ / 4)
  have hR' : 0 < R' := by positivity
  have hε' : 0 < ε' := by positivity
  let k := Local.nuR R'
  have hk : (0 : ℝ) < k := by exact_mod_cast Local.nuR_pos hR'
  let τ := Local.tauR R' ε'
  have hτ : τ ≤ 1 / 50 := min_le_left _ _
  have hτ' : 11 * aLJ * τ * (k : ℝ) ^ 2 ≤ ε' := by
    have h : τ ≤ ε' / (11 * aLJ * (k : ℝ) ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨τ, 103 / 100 * k * aLJ, Local.tauR_pos hR' hε', hτ, by positivity,
    fun {κ} x i h => ?_⟩
  by_contra! hc
  apply h
  rw [Gen.regular_iff ha]
  have hg : Local.Good R' ε' (Gen.resc a x) i :=
    Local.good_of_hexagonal hτ hR'.le (Nat.le_ceil _) hτ' (min_le_right _ _)
      (fun j hj => by by_contra hj'; exact (hc j hj').not_ge hj)
  obtain ⟨Q, π, h1, h2⟩ := hg
  exact ⟨Q, π, fun p hp => (h1 p hp).trans (min_le_left _ _), h2⟩

private lemma card_split (B A : Fin N → Prop) (y : κ → Plane) (rep : Fin N → κ)
    (M K : ℝ)
    (hA : ∀ T : Finset (Fin N), (∀ i ∈ T, Hexagonal τ y (rep i) ∧ A i) → (T.card : ℝ) ≤ K)
    (hB : ∀ T : Finset (Fin N), (∀ i ∈ T, Hexagonal τ y (rep i) ∧ ¬ A i ∧ B i) →
      (T.card : ℝ) ≤ hexCount τ y rep * M) :
    (Nat.card {i // B i} : ℝ) ≤ (1 + M) * hexCount τ y rep + K := by
  classical
  let T₀ := Finset.univ.filter fun i => ¬ Hexagonal τ y (rep i)
  let T₁ := Finset.univ.filter fun i => Hexagonal τ y (rep i) ∧ A i
  let T₂ := Finset.univ.filter fun i => Hexagonal τ y (rep i) ∧ ¬ A i ∧ B i
  have hsub : Finset.univ.filter B ⊆ T₀ ∪ T₁ ∪ T₂ := by
    intro i hi
    simp only [T₀, T₁, T₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
    tauto
  have h0 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h' : ((Finset.univ.filter B).card : ℝ) ≤ T₀.card + (T₁.card : ℝ) + T₂.card := by
    exact_mod_cast h0
  have he : hexCount τ y rep = T₀.card := by
    rw [hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  linarith [hA T₁ (fun i hi => (Finset.mem_filter.mp hi).2),
    hB T₂ (fun i hi => (Finset.mem_filter.mp hi).2)]

private lemma pack_bad (hτ : τ ≤ 1 / 50) (hr : 0 ≤ r) (y : κ → Plane)
    (rep : Fin N → κ) (T : Finset (Fin N)) (s : Fin N → κ)
    (hs : ∀ i ∈ T, Hexagonal τ y (s i))
    (hc : ∀ i ∈ T, ∃ j, ¬ Hexagonal τ y (rep j) ∧ ‖y (s i) - y (rep j)‖ ≤ r)
    (hinj : Function.Injective s) :
    (T.card : ℝ) ≤ hexCount τ y rep * (1 + 2 * r / d0) ^ 2 := by
  classical
  rw [hexCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine pack_union T (fun i => y (s i)) d0_pos ?_ hr _ (fun i => y (rep i)) ?_
  · intro i _ j hj hij
    obtain ⟨_, hν⟩ := hs j hj
    exact d0_le_iff.mpr (hν.le_dist hτ (hinj.ne hij))
  · intro i hi
    obtain ⟨j, hj, hd⟩ := hc i hi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hd⟩

/-- Free configurations (in particular hard walls). -/
theorem propagate_hard (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ 1 / 50 ∧ 0 < K ∧ ∀ {N : ℕ} (x : Fin N → Plane),
      (Gen.nDefective a R ε x : ℝ) ≤ K * hexCount τ (Gen.resc a x) id := by
  obtain ⟨τ, r, ht, hτ, hr, h⟩ := parameters ha hR hε
  refine ⟨τ, 1 + (1 + 2 * r / d0) ^ 2, ht, hτ, by positivity, fun {N} x => ?_⟩
  rw [← add_zero (_ * hexCount _ _ _)]
  refine card_split (fun i => ¬ Gen.Regular a R ε x i) (fun _ => False) _ _ _ _
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem (fun i hi => (hT i hi).2)]; simp)
    fun T hT => pack_bad hτ hr _ _ T id (fun i hi => (hT i hi).1) ?_ Function.injective_id
  intro i hi
  obtain ⟨j, hj, hd⟩ := h x i (hT i hi).2.2
  exact ⟨j, hj, by rw [norm_sub_rev]; exact hd⟩

/-- Frozen sites never enter the count on the right. The additive term is
`K' b(S)`, independent of compression, inverse temperature and container. -/
theorem propagate_frozen (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ K K' : ℝ, 0 < τ ∧ τ ≤ 1 / 50 ∧ 0 < K ∧ 0 ≤ K' ∧
    ∀ ℓ : ℝ, 0 < ℓ → ∀ (S : Finset Site) (Λ : Set Plane), Local.FrozenBox ℓ S Λ →
      ∀ {N : ℕ} (x : Fin N → Plane), (∀ i, x i ∈ Λ) →
      (Nat.card {i : Fin N // ¬ Gen.Regular a R ε
        (fun k => (a / ℓ) • Local.withFrozen ℓ S x k) (Sum.inl i)} : ℝ) ≤
      K * hexCount τ (Gen.resc ℓ (Local.withFrozen ℓ S x)) Sum.inl + K' * bdry S := by
  obtain ⟨τ, r, ht, hτ, hr, h⟩ := parameters ha hR hε
  refine ⟨τ, 1 + (1 + 2 * r / d0) ^ 2, (1 + 2 * (5 * aLJ + 4 * r) / d0) ^ 2,
    ht, hτ, by positivity, by positivity, fun ℓ hℓ S Λ hΛ N x hx => ?_⟩
  let z := fun k => (a / ℓ) • Local.withFrozen ℓ S x k
  let y := Gen.resc ℓ (Local.withFrozen ℓ S x)
  have he : Gen.resc a z = y := by
    funext k
    simp only [Gen.resc, z, y, smul_smul, show aLJ / a * (a / ℓ) = aLJ / ℓ by field_simp]
  let A := fun i => ∃ q ∉ S, ‖Gen.resc ℓ x i - triPoint aLJ q‖ ≤ r
  refine card_split (fun i => ¬ Gen.Regular a R ε z (Sum.inl i)) A y Sum.inl _ _ ?_ ?_
  · intro T hT
    rw [mul_comm _ (bdry S : ℝ)]
    refine strip_mobile hℓ hΛ hx d0_pos ?_ hr (fun i hi => (hT i hi).2)
    intro i _ j hj hij
    obtain ⟨_, hν⟩ := (hT j hj).1
    change d0 ≤ ‖y (Sum.inl i) - y (Sum.inl j)‖
    exact d0_le_iff.mpr (hν.le_dist hτ (j := Sum.inl i) (fun e => hij (Sum.inl.inj e)))
  · intro T hT
    refine pack_bad hτ hr y _ T Sum.inl (fun i hi => (hT i hi).1) ?_ (fun _ _ e => Sum.inl.inj e)
    intro i hi
    have hw := h z (Sum.inl i) (hT i hi).2.2
    rw [he] at hw
    obtain ⟨j | q, hj, hd⟩ := hw
    · exact ⟨j, hj, by rw [norm_sub_rev]; exact hd⟩
    · apply False.elim ((hT i hi).2.1 ⟨q.1, q.2, ?_⟩)
      rw [Gen.triPoint_resc hℓ, norm_sub_rev]
      exact hd

/-- All periodic images are retained. Translate the centre by minus the
period of its witness before packing, retaining its original mobile label. -/
theorem propagate_periodic {m n : ℝ} (ha : 0 < Gen.spacing m n) (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ 1 / 50 ∧ 0 < K ∧ ∀ b₁ b₂ : Site, ∀ {N : ℕ} (x : Fin N → Plane),
      (Nat.card {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R ε (lift m n b₁ b₂ x) (i, 0)} : ℝ) ≤
      K * hexCount τ (Gen.resc (Gen.spacing m n) (lift m n b₁ b₂ x)) (fun i => (i, 0)) := by
  obtain ⟨τ, r, ht, hτ, hr, h⟩ := parameters ha hR hε
  refine ⟨τ, 1 + (1 + 2 * r / d0) ^ 2, ht, hτ, by positivity, fun b₁ b₂ N x => ?_⟩
  let z := lift m n b₁ b₂ x
  let y := Gen.resc (Gen.spacing m n) z
  have hd : ∀ (g : Site) (i j : Fin N × Site),
      y (Local.tr g i) - y (Local.tr g j) = y i - y j := by
    intro g i j
    unfold y Gen.resc z lift
    simp only [Local.tr_apply, Local.perShift_add, Low.triPoint_add', ← add_assoc,
      ← smul_sub, add_sub_add_right_eq_sub]
  have ht' : ∀ (g : Site) (i : Fin N), Hexagonal τ y (i, 0) → Hexagonal τ y (i, g) := by
    intro g i hi
    simpa only [Local.tr_apply, zero_add] using
      hi.map (Local.tr g) (Local.tr g).bijective (hd g)
  rw [← add_zero (_ * hexCount _ _ _)]
  refine card_split (fun i => ¬ Gen.Regular _ R ε z (i, 0)) (fun _ => False) y
    (fun i => (i, 0)) _ _ (fun T hT => by
      rw [Finset.eq_empty_of_forall_notMem (fun i hi => (hT i hi).2)]; simp) ?_
  intro T hT
  have hw : ∀ i : Fin N, ∃ g : Site, i ∈ T →
      ∃ j, ¬ Hexagonal τ y (j, 0) ∧ ‖y (i, g) - y (j, 0)‖ ≤ r := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨⟨j, g⟩, hj, hij⟩ := h z (i, 0) (hT i hi).2.2
      refine ⟨-g, fun _ => ⟨j, fun hj' => hj (ht' g j hj'), ?_⟩⟩
      have he := hd (-g) (j, g) (i, 0)
      simp only [Local.tr_apply, add_neg_cancel, zero_add] at he
      rw [norm_sub_rev, he]
      exact hij
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hw
  exact pack_bad hτ hr y _ T (fun i => (i, g i)) (fun i hi => ht' _ _ (hT i hi).1)
    hg (fun _ _ h' => congrArg Prod.fst h')

end LJ.Exp.Finite
