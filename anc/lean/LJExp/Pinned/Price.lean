import LJExp.Pinned.Main
import LJExp.Pinned.Stress
import LJExp.Comparison.Price

/-! # The retained integral in the exact lattice case

The free coordinates survive deletion. Reindex them inside the retained
set, use the comparison at the mean positions, and charge the remaining
pins to the original fixed set.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Dictionary

variable {N M : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {z : c.Space}

def retainedIndex (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z) :
    c.I ↪ Fin M where
  toFun i := e.symm ⟨i.1, Labels.free_kept p.ok (Labels.Labelled.border_eq hz.2) i.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : c.Survivors d p z => x.1) (e.symm.injective h))

lemma retained_index_val (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z) (i : c.I) :
    (e (retainedIndex hz e i)).1 = i.1 := by
  change (e (e.symm ⟨i.1,Labels.free_kept p.ok (Labels.Labelled.border_eq hz.2) i.2⟩)).1 = i.1
  rw [e.apply_symm_apply]

lemma retained_free (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z) (v : c.Space)
    (i : c.I) : c.retained (Subtype.val ∘ e) v (retainedIndex hz e i) = v i := by
  change c.T v (e (retainedIndex hz e i)).1 = _
  rw [retained_index_val,c.T_apply,dite_eq_right i.2]

lemma retained_fixed (hz : z ∈ c.sites d p) (e : Fin M ≃ c.Survivors d p z) (v : c.Space)
    (j : Fin M) (hj : j ∉ Set.range (retainedIndex hz e)) :
    c.retained (Subtype.val ∘ e) v j = 0 := by
  have h : (e j).1 ∈ c.s := by
    by_contra h'
    exact hj ⟨⟨(e j).1,h'⟩,e.injective (Subtype.ext (retained_index_val hz e _))⟩
  change c.T v (e j).1 = _
  rw [c.T_apply,dite_eq_left h]

/-- Direct `Comparison.Vibrations` for a retained mean which is a rigid
lattice piece with a filled collar. `B` is an integer bound on its diameter
in lattice units and on the square root of the number of occupied sites. -/
theorem lattice_vibrations {m n tp : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ J : ℝ, 0 < κ₀ ∧ 0 < J ∧ ∃ R : ℕ, 4 ≤ R ∧ ∀ᶠ B : ℕ in atTop,
      ∀ {κ β t L D : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Ioo 1 tp → 0 ≤ D →
      1 + Real.log B ≤ 3 * Real.log (2*L) →
      ∀ {N M : ℕ} {c : Fiber N} {p : Geometry} {z : c.Space}
        (hz : z ∈ c.sites (canonical m n β t L) p)
        (e : Fin M ≃ c.Survivors (canonical m n β t L) p z),
        c.l < M → M ≤ B^2 →
        ∀ a : Fin M → Low.Site, Function.Injective a →
          (∀ i j, ‖triPoint 1 (a j - a i)‖ ≤ B) → filled R a (retainedIndex hz e) →
          ∀ U : Plane ≃ₗᵢ[ℝ] Plane,
            (∀ i j, c.Y (canonical m n β t L) p (e i).1 - c.Y (canonical m n β t L) p (e j).1 =
              U (triPoint (ell m n t) (a i-a j))) →
            Comparison.Vibrations (canonical m n β t L) p χ κ J D c := by
  obtain ⟨k,r,C,hk,hr,-,hC,R,hR,h⟩ := lattice_upper hn hm hχ htp
  refine ⟨k,3*C,hk,by positivity,R,hR,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with B h₁ hB
  intro κ β t L D hκ hκ' hb ht hD hlog N M c p z hz e hl hM a ha hd hf U hy
  let d := canonical m n β t L
  have ht' : t ∈ Icc (1-r) tp := ⟨by linarith [ht.1],ht.2.le⟩
  obtain ⟨b,hb'⟩ := h₁ hκ hκ' hb ht' ha hM hd (retainedIndex hz e) hl hf
    (c.retained (Subtype.val ∘ e)) (retained_free hz e) (retained_fixed hz e)
    (c.Y d p ∘ (Subtype.val ∘ e)) U hy
  refine ⟨z,hz,M,e,fun η hη => ⟨b,hb'.trans (ee_mono ?_)⟩⟩
  have hmn : M ≤ N := by
    simpa using Fintype.card_le_of_injective (Subtype.val ∘ e)
      (Subtype.val_injective.comp e.injective)
  have hk' : (M:ℝ) - c.l ≤ c.k := by
    have hc : M ≤ c.k + c.l := hmn.trans_eq c.counts.symm
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hc)
  have hs : (c.k : ℝ) ≤ Comparison.strainCost c d p :=
    le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have hlog' := Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul (hk'.trans hs) hlog
    (by linarith) ((Nat.cast_nonneg _).trans hs)) hC.le
  change (c.l:ℝ) * fBeta m n χ κ β d.ℓ + C * ((M:ℝ)-c.l) * (1+Real.log B) ≤
    (c.l:ℝ) * fBeta m n χ κ β d.ℓ + 3*C * Real.log (2*L) * Comparison.strainCost c d p + D + η
  linarith only [h₂,hD,hη]

end LJ.Exp.Pinned
