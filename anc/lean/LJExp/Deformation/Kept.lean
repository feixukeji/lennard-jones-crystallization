import LJExp.Deformation.Resistance
import LJExp.Pinned.Price

/-! # The physical forms on a retained mean

No global lattice coordinates are used. The estimates include every pair
with a free end. The label enumeration and the choice of a sample in the
class do not enter the constants.
-/

open Function Set Filter
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Dictionary Pinned

variable {N M : ℕ} {c : Fiber N} {d : Box} {p : Geometry} {z : c.Space}

def coordinates (e : Fin M ≃ c.Survivors d p z) :=
  Gen.resc d.ℓ (c.Y d p ∘ (Subtype.val ∘ e))

def anchors (e : Fin M ≃ c.Survivors d p z) (i : Fin M) := (e i).val ∈ c.s

lemma locked (e : Fin M ≃ c.Survivors d p z) (u : c.Space) :
    Labels.Locked (anchors e) (c.retained (Subtype.val ∘ e) u) := by
  intro i hi
  unfold anchors at hi
  change c.T u (e i).1 = _
  rw [c.T_apply,dite_eq_left hi]

lemma kept_separation (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (i j : Fin M) (hij : i ≠ j) :
    aLJ/2 ≤ ‖coordinates e i-coordinates e j‖ :=
  Labels.kept_separated p.ok (f.atMean hz).forward (e i) (e j) (e.injective.ne hij)

lemma clean_at_mean (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (i : Fin M) (hi : ¬anchors e i) (j : Fin M)
    (hij : ‖coordinates e j-coordinates e i‖ ≤ p.r/3*aLJ) :
    Local.Hexagonal p.q (coordinates e) j := by
  have hk : fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) :=
    Labels.Labelled.border_eq hz.2
  obtain ⟨ν,hν⟩ := (f.atMean hz).trim_clean p.ok hk (e j) ⟨(e i).1,hi,hij⟩
  have hg := hν.map (y' := coordinates e) e.symm e.symm.bijective (by
    intro k l; simp [coordinates,Gen.resc,Labels.restrictTo])
  rw [e.symm_apply_apply] at hg
  exact ⟨_,hg⟩

lemma kept_buffer (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) : Buffered (anchors e) (coordinates e) := by
  intro i hi j hj
  obtain ⟨ν,hν⟩ := clean_at_mean f hz e i hi j (hj.trans
    (mul_le_mul_of_nonneg_right (by linarith [p.ok.radius]) aLJ_pos.le))
  exact ⟨ν,Labels.relax hν p.ok.test⟩

lemma kept_anchor (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (i : c.I) : ∃ j, anchors e j := by
  let _ : Nonempty (Fin M) := ⟨retainedIndex hz e i⟩
  obtain ⟨j,hj⟩ := Labels.bad_exists (le_refl (1/50:ℝ)) (coordinates e)
  exact ⟨j,by_contra fun h => hj ((kept_buffer f hz e).center h)⟩

lemma kept_length (h : Regime d) (f : c.Facts d p)
    (e : Fin M ≃ c.Survivors d p z) (i j : Fin M) :
    length (coordinates e) i j ≤ 4*d.L/d.ℓ := by
  have hL := zero_le_one.trans h.side
  have hy (k : Fin N) : ‖c.Y d p k‖ ≤ 2*d.L := by
    apply le_of_sq_le_sq _ (by positivity)
    have hc (a) := pow_le_pow_left₀ (f.square k a).1 (f.square k a).2 2
    rw [Low.norm_two]
    linarith only [hc 0,hc 1,sq_nonneg d.L]
  rw [length,coordinates,Labels.resc_norm h.spacing,Function.comp_apply,Function.comp_apply,
    mul_div_right_comm,div_right_comm,div_self aLJ_pos.ne',one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by simp only [Function.comp_apply]; linarith [hy (e i).1,hy (e j).1])) h.spacing.le

theorem kept_pair (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (u : c.Space) (i j : Fin M) :
    let v := c.retained (Subtype.val ∘ e) u
    let y := coordinates e
    ‖v j-v i‖^2 ≤ 128*overlap*(1+Real.log (1+200*length y i j))*shortSq y v :=
  pair_resistance (kept_separation f hz e) (kept_buffer f hz e) (locked e u) i j

theorem kept_point (h : Regime d) (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (u : c.Space) (i : c.I) :
    ‖u i‖^2 ≤ 128*overlap*(1+Real.log (1+200*(4*d.L/d.ℓ))) *
      shortSq (coordinates e) (c.retained (Subtype.val ∘ e) u) := by
  obtain ⟨j,hj⟩ := kept_anchor f hz e i
  have q := kept_pair f hz e u j (retainedIndex hz e i)
  dsimp only at q
  rw [retained_free hz e,locked e u j hj,sub_zero] at q
  refine q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (kept_length h f e _ _) (by norm_num)))))
      (mul_nonneg (by norm_num) overlap_nonneg)) (shortSq_nn _ _))
  have := aLJ_pos
  unfold length; positivity

theorem kept_form (h : Regime d) (f : c.Facts d p) (hz : z ∈ c.sites d p)
    (e : Fin M ≃ c.Survivors d p z) (u : c.Space) :
    let v := c.retained (Subtype.val ∘ e) u
    physicalForm d.n (coordinates e) v ≤ formCost d.n * shortSq (coordinates e) v :=
  physical_bound h.hn (kept_separation f hz e) (kept_buffer f hz e) (locked e u)

theorem kept_tail {n ε : ℝ} (hn : 2 < n) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {N M : ℕ} {c : Fiber N} {d : Box} {p : Geometry} {z : c.Space},
    c.Facts d p → z ∈ c.sites d p →
    ∀ (e : Fin M ≃ c.Survivors d p z) (u : c.Space),
      let v := c.retained (Subtype.val ∘ e) u
      let y := coordinates e
      ∑ i, ∑ j ∈ Finset.univ.erase i, (if R ≤ length y i j then
        weight n (length y i j)*‖v j-v i‖^2 else 0) ≤ ε * shortSq y v := by
  obtain ⟨R,hR,ht⟩ := physical_tail hn he
  refine ⟨R,hR,?_⟩
  intro N M c d p z f hz e u v y
  have hdec : (fun a b : Fin M => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin M)) := Subsingleton.elim _ _
  have eq (i : Fin M) : Finset.univ.erase i =
      @Finset.erase (Fin M) (fun a b => Classical.propDecidable (a=b)) Finset.univ i :=
    congrArg (fun h : DecidableEq (Fin M) => @Finset.erase (Fin M) h Finset.univ i) hdec.symm
  simp_rw [eq]
  exact ht (kept_separation f hz e) (kept_buffer f hz e) (locked e u)

end LJ.Exp.Deformation
