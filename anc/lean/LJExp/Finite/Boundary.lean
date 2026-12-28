import LJExp.Finite.Cut
import LJLow.ProofWalls

/-!
# The frozen boundary strip

No connectivity or convexity is assumed. A path of unit steps finds a boundary
site. Packing bounds both the number of sites in a strip and the number of
separated mobile centres there.
-/

open MeasureTheory Set

namespace LJ.Exp.Finite

open Low (Site bdr)

variable {S : Finset Site} {p q : Site} {ℓ r : ℝ}

lemma norm_unit (d : Site) (h : d.1.natAbs + d.2.natAbs = 1) : ‖triPoint 1 d‖ = 1 := by
  have hd : d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
    simp only [Prod.ext_iff]; omega
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [norm_triPoint_sq, hexNat_cast]
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num

lemma mem_edge (hp : p ∈ S) (hq : q ∉ S) (hd : ‖triPoint 1 (q - p)‖ = 1) :
    p ∈ bdr 1 1 S := by
  classical
  refine Finset.mem_filter.mpr ⟨hp, q, hq, ?_⟩
  rw [norm_sub_rev, ← Low.triPoint_sub', hd]

lemma bdry_eq (S : Finset Site) : bdry S = (bdr 1 1 S).card := by
  classical
  let e : {p : S // ∃ q : Site, q ∉ S ∧ ‖triPoint 1 (q - p.1)‖ = 1} → bdr 1 1 S :=
    fun p => ⟨p.1.1, by obtain ⟨q, hq, hd⟩ := p.2; exact mem_edge p.1.2 hq hd⟩
  have he : Function.Bijective e := by
    refine ⟨fun p q h => Subtype.ext (Subtype.ext (congrArg (fun z : bdr 1 1 S => z.1) h)), fun p => ?_⟩
    obtain ⟨hp, q, hq, hd⟩ := Finset.mem_filter.mp p.2
    rw [norm_sub_rev, ← Low.triPoint_sub'] at hd
    have hl := Low.norm_triPoint_pos one_pos (sub_ne_zero.mpr (show q ≠ p.1 from
      fun h => hq (h.symm ▸ hp)))
    exact ⟨⟨⟨_, hp⟩, q, hq, hd.antisymm hl⟩, rfl⟩
  rw [bdry, Nat.card_eq_of_bijective e he, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma bdry_pos (hS : S.Nonempty) : 1 ≤ bdry S := by
  rw [bdry_eq]
  obtain ⟨p, hp, hm⟩ := S.exists_max_image Prod.fst hS
  have hx : p + (1, 0) ∉ S := by
    intro h
    have := hm _ h
    simp at this
  exact Finset.card_pos.mpr ⟨p, mem_edge hp hx (by rw [add_sub_cancel_left]; exact norm_unit _ rfl)⟩

lemma supN_le_norm (d : Site) : (Gen.supN d : ℝ) ≤ 2 * ‖triPoint 1 d‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_triPoint_sq]
  nlinarith [Gen.supN_sq_le d, Nat.cast_nonneg (α := ℝ) (OAI.SharpPlanar.hexNat d)]

private lemma step_to (hpq : p ≠ q) :
    ∃ z : Site, ‖triPoint 1 (z - p)‖ = 1 ∧
      (z.1 - q.1).natAbs + (z.2 - q.2).natAbs + 1 ≤
        (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rw [Ne, Prod.ext_iff] at hpq
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact ⟨(p.1 + 1, p.2), norm_unit _ (by simp), by dsimp; omega⟩
  · rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun e => hpq ⟨h, e⟩) with h' | h'
    · exact ⟨(p.1, p.2 + 1), norm_unit _ (by simp), by dsimp; omega⟩
    · exact ⟨(p.1, p.2 - 1), norm_unit _ (by simp), by dsimp; omega⟩
  · exact ⟨(p.1 - 1, p.2), norm_unit _ (by simp), by dsimp; omega⟩

private lemma path_to_edge {p : Site} (hp : p ∈ S) (hq : q ∉ S) :
    ∃ z ∈ bdr 1 1 S, ‖triPoint 1 z - triPoint 1 p‖ ≤
      ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs : ℕ) := by
  obtain ⟨s, hs, hlt⟩ := step_to (show p ≠ q from fun e => hq (e ▸ hp))
  by_cases h : s ∈ S
  · obtain ⟨z, hz, hd⟩ := path_to_edge h hq
    refine ⟨z, hz, (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 s) _).trans ?_⟩
    rw [← Low.triPoint_sub' 1 s p, hs]
    refine (add_le_add_left hd 1).trans ?_
    exact_mod_cast hlt
  · exact ⟨p, mem_edge hp h hs, by rw [sub_self, norm_zero]; positivity⟩
termination_by (p.1 - q.1).natAbs + (p.2 - q.2).natAbs
decreasing_by omega

lemma near_edge (hp : p ∈ S) (hq : q ∉ S) :
    ∃ z ∈ bdr 1 1 S, ‖triPoint 1 z - triPoint 1 p‖ ≤ 4 * ‖triPoint 1 p - triPoint 1 q‖ := by
  obtain ⟨z, hz, hd⟩ := path_to_edge hp hq
  refine ⟨z, hz, hd.trans ?_⟩
  have he : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs ≤ 2 * Gen.supN (p - q) := by
    simp only [Gen.supN, Prod.fst_sub, Prod.snd_sub]; omega
  have he' : (((p.1 - q.1).natAbs + (p.2 - q.2).natAbs : ℕ) : ℝ) ≤
      2 * (Gen.supN (p - q) : ℝ) := by exact_mod_cast he
  rw [← Low.triPoint_sub']
  linarith [supN_le_norm (p - q)]

/-- Packing in the union of equal discs. -/
lemma pack_union {ι κ : Type} (T : Finset ι) (y : ι → Plane) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : Local.Sep ρ y T) (hr : 0 ≤ r) (A : Finset κ) (x : κ → Plane)
    (h : ∀ i ∈ T, ∃ k ∈ A, ‖y i - x k‖ ≤ r) :
    (T.card : ℝ) ≤ A.card * (1 + 2 * r / ρ) ^ 2 := by
  classical
  let F := fun k => T.filter fun i => ‖y i - x k‖ ≤ r
  have hs : T ⊆ A.biUnion F := by
    intro i hi
    obtain ⟨k, hk, hd⟩ := h i hi
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hi, hd⟩⟩
  have hf : ∀ k, ((F k).card : ℝ) ≤ (1 + 2 * r / ρ) ^ 2 := fun k =>
    Local.card_le_disc hρ hr (F k) y
      (fun i hi j hj => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (x k) (fun i hi => (Finset.mem_filter.mp hi).2)
  calc
    _ ≤ ∑ k ∈ A, ((F k).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ A, (1 + 2 * r / ρ) ^ 2 := Finset.sum_le_sum fun k _ => hf k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The strip contains at most `81 u² b(S)` sites at distance `≤ u` in lattice units. -/
theorem strip_card (S : Finset Site) {u : ℝ} (hu : 1 ≤ u) :
    ((bdr 1 u S).card : ℝ) ≤ 81 * u ^ 2 * bdry S := by
  classical
  have hs : Local.Sep 1 (triPoint 1) (bdr 1 u S) := by
    intro i _ j _ hij
    rw [← Low.triPoint_sub']
    exact Low.norm_triPoint_pos one_pos (sub_ne_zero.mpr hij)
  refine (pack_union _ _ one_pos hs (r := 4 * u) (by linarith) (bdr 1 1 S) (triPoint 1)
    (fun p hp => ?_)).trans ?_
  · obtain ⟨hp', q, hq, h⟩ := Finset.mem_filter.mp hp
    obtain ⟨z, hz, hd⟩ := near_edge hp' hq
    exact ⟨z, hz, by rw [norm_sub_rev]; linarith⟩
  rw [bdry_eq, mul_comm (81 * _)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)

/-- Mobile centres near any frozen site, in the units used for the hexagon test.
Only separated centres are counted. The constant does not depend on `ℓ`. -/
theorem strip_mobile {ι : Type} (hℓ : 0 < ℓ) {Λ : Set Plane} (hΛ : Local.FrozenBox ℓ S Λ)
    {x : ι → Plane} (hx : ∀ i, x i ∈ Λ) {T : Finset ι} {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : Local.Sep ρ (Gen.resc ℓ x) T) (hr : 0 ≤ r)
    (ht : ∀ i ∈ T, ∃ q ∉ S, ‖Gen.resc ℓ x i - triPoint aLJ q‖ ≤ r) :
    (T.card : ℝ) ≤ bdry S * (1 + 2 * (5 * aLJ + 4 * r) / ρ) ^ 2 := by
  have ha := aLJ_pos
  rw [bdry_eq]
  refine pack_union T _ hρ hsep (by positivity) _ (triPoint aLJ) ?_
  intro i hi
  obtain ⟨q, hq, hd⟩ := ht i hi
  obtain ⟨p, hp, hpv⟩ := hΛ.2 _ (hx i)
  have h1 : ‖Gen.resc ℓ x i - triPoint aLJ p‖ ≤ aLJ := by
    rw [Gen.resc, Gen.triPoint_resc hℓ, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Low.voronoi_dist hℓ hpv) (by positivity)).trans
      (le_of_eq (div_mul_cancel₀ _ hℓ.ne'))
  obtain ⟨z, hz, he⟩ := near_edge hp hq
  have h2 := mul_le_mul_of_nonneg_left he ha.le
  rw [← Low.triPoint_sub', ← Low.triPoint_sub', mul_left_comm aLJ 4,
    ← Gen.triPoint_one_norm _ ha, ← Gen.triPoint_one_norm _ ha, Low.triPoint_sub',
    Low.triPoint_sub'] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (triPoint aLJ p) (Gen.resc ℓ x i) (triPoint aLJ q)
  rw [norm_sub_rev (triPoint aLJ p) (Gen.resc ℓ x i)] at h3
  refine ⟨z, hz, (norm_sub_le_norm_sub_add_norm_sub _ (triPoint aLJ p) _).trans ?_⟩
  rw [norm_sub_rev (triPoint aLJ p) (triPoint aLJ z)]
  linarith

end LJ.Exp.Finite
