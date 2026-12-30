import LJExp.Atlas.Replacement.Main
import LJExp.Atlas.MatchedPrice
import LJExp.Finite.Exact.Wide.Physical

/-! # Uniform bound for both intrinsic error terms

The mass interpolation controls the value difference. The second
term uses the same model with an independently selected coupling in
each chart. Restricting the certified collar does not change the flag
permutations or either energy.
-/

open Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Gap Pinned Comparison
open Labels (Stars)

variable {m n tp : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 1100000 in
theorem intrinsic_error (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ R q₀ C : ℝ, 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧ 0 < C ∧
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j] {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
    let ℓ := ell m n t
    let W := Wz m n χ κ β
    ∀ L : Response, Expansion W n ℓ A L → Forces W n ℓ B →
    ∀ {p : Geometry} {r S : ℝ}, p.q ≤ q₀ → R ≤ r → 1 ≤ S → 20*(4*S/ℓ) ≤ j →
    ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
    let d := canonical m n β t S
    f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
    (∃ i, anchors e i) →
    ∀ s : Stars (far (anchors e) (coordinates e) r) p.q (coordinates e),
      nontorus d χ κ L j s (f.retained (Subtype.val ∘ e)) ≤ C*strainCost f d p*H j := by
  obtain ⟨k₁,η₁,hk₁,hη₁,hη₁',h₁⟩ := graph_pressure_wide hn hm hχ htp
  obtain ⟨k₂,η₂,R₂,q₂,hk₂,hη₂,_,hR₂,hq₂,hq₂',h₂⟩ := replace_work hn hm hχ htp
  have hη : min η₁ η₂ ≤ 1/2 := (min_le_left _ _).trans hη₁'
  refine ⟨min k₁ k₂,min η₁ η₂,lt_min hk₁ hk₂,lt_min hη₁ hη₂,hη,?_⟩
  intro κ hκ hκ' A B hA hB
  obtain ⟨C,R₁,q₁,hC,hR₁,hq₁,_,h₃⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨D,hD,h₄⟩ := h₂ A B hA hB
  refine ⟨max R₁ R₂,min q₁ q₂,C+2*D,hR₁.trans (le_max_left _ _),lt_min hq₁ hq₂,
    (min_le_right _ _).trans hq₂',by positivity,?_⟩
  filter_upwards [h₃,h₄] with j hj hj'
  intro inst β t hβ ht ℓ W L hx hf p r S hq hr hS hsize N M f z d h hz e pin s
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp hq
  have ht₁ : t ∈ Icc (1-η₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-η₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  have hq₀ : 0 < p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
  have hl : 0 < d.ℓ := ell_pos hn hm (by linarith [ht.1] : 0 < t)
  let y := coordinates e
  let T := f.retained (Subtype.val ∘ e)
  have hd (i k) : length y i k ≤ j :=
    (Finite.Exact.Wide.diameter hl h e i k).trans
      (by change 20*(4*S/d.ℓ) ≤ j at hsize
          change 4*S/d.ℓ ≤ j
          linarith [show 0 ≤ 4*S/d.ℓ by positivity])
  have hd' (i k) : ‖y i-y k‖ ≤ j*aLJ := (div_le_iff₀ aLJ_pos).mp (hd k i)
  have h₇ := hj hβ ht₁ hq₀ h₅ (kept_separation h hz e) hd' pin (shrink s hr₁)
    (retainedIndex hz e) T (free_range hz e) (retained_free hz e) (locked e)
  rw [shrink_model] at h₇
  have h₈ := hj' hκ (hκ'.trans (min_le_right _ _)) hβ ht₂ L hx hf hq₀ h₆ hr₂
    (kept_separation h hz e) hd pin s (retainedIndex hz e) T (free_range hz e)
    (retained_free hz e) (locked e)
  have hh := zero_le_one.trans (H_one j)
  have hk : (f.k:ℝ) ≤ strainCost f d p := le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have hc₁ : (Fintype.card (Fin M):ℝ)-Fintype.card f.I ≤ strainCost f d p := by
    have he := Labels.counts (anchors e)
    rw [(counts hz e).2] at he
    have eq : (Labels.kCount (anchors e):ℝ)+f.l = Fintype.card (Fin M) := by exact_mod_cast he
    change (Fintype.card (Fin M):ℝ) - (f.l:ℝ) ≤ _
    linarith only [eq,(Nat.cast_le (α := ℝ) |>.mpr (counts hz e).1).trans hk]
  have hc₂ : (Labels.kCount (anchors e):ℝ) + Labels.strain p.q y ≤ 2*strainCost f d p :=
    (add_le_add (Nat.cast_le.mpr (counts hz e).1) le_rfl).trans (kept_strain h hz e)
  refine (add_le_add (sub_le_iff_le_add'.mpr h₇) h₈).trans ?_
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁ hC.le) hh
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂ hD.le) hh
  exact (add_le_add ha hb).trans_eq (by ring)

end LJ.Exp.Atlas
