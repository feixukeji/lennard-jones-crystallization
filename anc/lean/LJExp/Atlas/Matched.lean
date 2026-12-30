import LJExp.Atlas.Expectation
import LJExp.Deformation.Actual
import LJExp.Comparison.OccupiedArea

/-! # Applying the area and stress estimates to the actual class means -/

open Finset MeasureTheory Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Pinned Comparison
open LJ.Exp.Vibration (compression weightSum weightSum_nonneg)
open Labels (Stars)

variable {N M j : ℕ} {d : Box} {f : Fiber N} {p : Geometry} {z : f.Space}
  {m n κ β t tp R : ℝ} {χ : ℝ → ℝ}

lemma free_range (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z) (i : Fin M) :
    anchors e i ↔ i ∉ Set.range (retainedIndex hz e) := by
  constructor
  · rintro h ⟨k,rfl⟩
    unfold anchors at h
    rw [retained_index_val] at h
    exact k.2 h
  exact fun hi => by_contra fun h =>
    hi ⟨⟨(e i).1,h⟩,e.injective (Subtype.ext (retained_index_val hz e _))⟩

lemma counts (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z) :
    Labels.kCount (anchors e) ≤ f.k ∧ Labels.lCount (anchors e) = f.l := by
  refine ⟨?_,?_⟩
  · rw [Labels.kCount,Fintype.card_subtype]
    exact pins_card e
  have he : Faces.free (anchors e) = univ.map (retainedIndex hz e) := by
    ext i
    simp [Faces.free,free_range hz,Set.mem_range]
  rw [← Faces.free_card,he,card_map,card_univ]
  rfl

lemma strain_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (q : ℝ) (y : J → Plane) : Labels.strain q (y ∘ e) ≤ Labels.strain q y := by
  rw [Labels.strain,Labels.strain,← Equiv.sum_comp e]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Local.Hexagonal q (y ∘ e) i
  swap
  · rw [Labels.deviation_bad hi]; simpa using sq_nonneg (Labels.deviation q y (e i))
  obtain ⟨ν,hν⟩ := hi
  apply pow_le_pow_left₀ (Labels.deviation_spec hν).2.tau_nonneg _ 2
  have hn : (Labels.tests q (y ∘ e) i).Nonempty :=
    ⟨(ν,0),mem_filter.mpr ⟨mem_univ _,hν⟩⟩
  rw [Labels.deviation,dite_eq_left hn,sup'_le_iff]
  intro a ha
  have h := (mem_filter.mp ha).2
  have hg := (Labels.deviation_spec (h.map (y' := y) e e.bijective (fun _ _ => rfl))).2
  exact (div_le_iff₀ (sq_pos_of_pos aLJ_pos)).mpr (max_le (hg.len a.2) (hg.side a.2))

lemma kept_cost (h : Regime d) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (hN : rT d.m d.n d.t = densityBox d.m d.n d.L N) (e : Fin M ≃ f.Survivors d p z) :
    f.k + Labels.strain p.q (coordinates e) ≤ 2 * strainCost f d p := by
  refine le_trans (add_le_add le_rfl ?_) (matched_area h hf hN hz).2
  exact strain_reindex e p.q (Gen.resc d.ℓ
    (Labels.restrictTo p.τ₀ (Gen.resc d.ℓ (f.X z)) (f.Y d p)))

lemma kept_area (h : Regime d) (hz : z ∈ f.sites d p)
    (hN : rT d.m d.n d.t = densityBox d.m d.n d.L N) (e : Fin M ≃ f.Survivors d p z) :
    (Real.sqrt 3/2*d.ℓ^2)⁻¹*d.L^2 - Labels.lCount (anchors e) ≤ f.k := by
  have hL := zero_le_one.trans h.side
  have hr : rT d.m d.n d.t * d.L^2 ≤ N := by
    refine (mul_le_mul_of_nonneg_left (area_lower hL d.m d.n)
      (rT_pos h.hn h.hm (zero_lt_one.trans h.ht)).le).trans_eq ?_
    rw [hN,densityBox,div_mul_cancel₀ _ (area_pos hL d.m d.n).ne']
  rw [(counts hz e).2]
  change rT d.m d.n d.t * d.L^2 - f.l ≤ _
  linarith only [hr,show (f.k:ℝ)+f.l=N by exact_mod_cast f.counts]

lemma kept_square (hf : f.Facts d p) (e : Fin M ≃ f.Survivors d p z) :
    Labels.Square 1 d.L (f.Y d p ∘ (Subtype.val ∘ e)) := by
  refine ⟨WithLp.toLp 2 (fun _ => d.L/2), LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  intro i j
  change |f.Y d p (e i).1 j - d.L/2| ≤ 1*d.L/2
  rw [abs_le]
  constructor <;> linarith [(hf.square (e i).1 j).1,(hf.square (e i).1 j).2]

lemma matched_stress [NeZero j] {A B c b : ℝ} {L : Response}
    (h : Regime d) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (hN : rT d.m d.n d.t = densityBox d.m d.n d.L N) (e : Fin M ≃ f.Survivors d p z)
    (hR : 0 ≤ R) (s : Stars (Gap.far (anchors e) (coordinates e) R) p.q (coordinates e))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : Expansion (Wz d.m d.n χ κ d.β) d.n d.ℓ A L)
    (h₂ : Forces (Wz d.m d.n χ κ d.β) d.n d.ℓ B)
    (hm : Moments (Vibration.energy d.m d.n χ κ d.β d.ℓ j) (b * H j))
    (hi : Integrable (compression d.m d.n χ κ d.β d.ℓ)
      (density (Vibration.energy d.m d.n χ κ d.β d.ℓ j)))
    (h₃ : Pinned.average (Vibration.energy d.m d.n χ κ d.β d.ℓ j)
      (compression d.m d.n χ κ d.β d.ℓ) / (j:ℝ)^2 ∈ Icc 0 c) :
    prediction s d.m d.n χ κ d.β d.ℓ L j ≤
      (5*c+2000*(16*A*d.a+8*B)*weightSum d.n*b)*strainCost f d p*H j := by
  have hfree (i) (hi : ¬anchors e i) : ¬Gap.far (anchors e) (coordinates e) R i :=
    not_not.mpr (Labels.center_near hi hR)
  have he := area_stress h.spacing h.hn ha hb h₁ h₂ hm hi h₃ s hfree (zero_le_one.trans h.side)
    (kept_square hf e) (Nat.cast_nonneg _) (kept_area h hz hN e)
  have hh := kept_cost h hf hz hN e
  have hk : (Labels.kCount (anchors e):ℝ) ≤ f.k := Nat.cast_le.mpr (counts hz e).1
  have hw := weightSum_nonneg d.n
  have h₄ := H_one j
  have h₅ := Labels.strain_nonneg p.q (coordinates e)
  have h₆ : 0 ≤ strainCost f d p := by linarith only [h₅,hh,Nat.cast_nonneg (α := ℝ) f.k]
  have h₇ : 0 ≤ H j := zero_le_one.trans h₄
  have hl := h.spacing
  have h₈ : d.ℓ ≤ d.a := ell_le h.hn h.hm h.ht.le
  have h₉ : budget (anchors e) p.q (coordinates e) ≤ 20000*strainCost f d p := by
    unfold budget; linarith only [hh,hk]
  refine he.trans ?_
  conv_rhs => rw [add_mul (5*c),add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (show (f.k:ℝ)/2 + Labels.strain p.q (coordinates e) +
      2*Labels.kCount (anchors e) ≤ 5*strainCost f d p by linarith only [hk,hh,h₅]) hc).trans
      (by linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 5*c*strainCost f d p by positivity)])
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul
        (add_le_add (mul_le_mul_of_nonneg_left h₈ (by positivity : 0 ≤ 16*A)) (le_refl (8*B)))
          h₉ (budget_nn _ _ _) (by have := hl.trans_le h₈; positivity)) hw)
          (by positivity : 0 ≤ b*H j)) (by norm_num : (0:ℝ) ≤ 12)).trans ?_
    have := hl.trans_le h₈
    linarith only [show 0 ≤ (16*A*d.a+8*B)*strainCost f d p*weightSum d.n*b*H j by positivity]

end LJ.Exp.Atlas
