import LJExp.Comparison.OccupiedArea
import LJExp.Pinned.Main

/-! # A discrete extension of physical displacements

All lengths in this file are in the units of `Local.HexAt`. Sample the
field at nearest particles on a fine auxiliary lattice. A sampling edge
where the values differ has a free endpoint, so the two particles
are neighbours. The choice at ties is immaterial.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Local Labels Low

variable {I : Type} [Fintype I] [Nonempty I] {y u : I → Plane} {K : I → Prop}
  {i j : I} {a b : Plane} {q : ℝ}

def nearest (y : I → Plane) (a : Plane) : I :=
  (univ.exists_min_image (fun i => ‖a-y i‖) univ_nonempty).choose

lemma nearest_le (y : I → Plane) (a : Plane) (i : I) :
    ‖a-y (nearest y a)‖ ≤ ‖a-y i‖ :=
  (univ.exists_min_image (fun i => ‖a-y i‖) univ_nonempty).choose_spec.2 i (mem_univ _)

lemma free_distance (hg : Hexagonal (1/50) y (nearest y a)) :
    ‖a-y (nearest y a)‖ ≤ 67/100*aLJ := by
  let i := nearest y a
  obtain ⟨ν,h⟩ := hg
  have ha := aLJ_pos
  let d := ‖a-y i‖
  by_contra! e
  have hd : 67/100*aLJ < d := e
  have hd0 : 0 < d := (by positivity : 0 < 67/100*aLJ).trans hd
  let v := d⁻¹ • (a-y i)
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hd0.ne'
  obtain ⟨Q,hQ⟩ := h.near_frame
  obtain ⟨p,hp,hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map,hv])
  obtain ⟨k,rfl⟩ := eu_surj p hp
  have hi : √3/2*aLJ ≤ inner ℝ (Q (ev (eu k))) v := by
    have aux := Q.inner_map_map (ev (eu k)) (Q.symm v)
    rw [Q.apply_symm_apply] at aux
    rwa [aux]
  let w := y (ν k)-y i
  have hw : 78/100*aLJ ≤ inner ℝ w v := by
    have e' := abs_real_inner_le_norm (w-Q (ev (eu k))) v
    rw [hv,mul_one,inner_sub_left] at e'
    have hs : 173/100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [(abs_le.mp (e'.trans (hQ k))).1,hi,mul_le_mul_of_nonneg_right hs ha.le,ha]
  have e₁ : inner ℝ (a-y i) w = d*inner ℝ w v := by
    rw [show v = _ from rfl,real_inner_smul_right,real_inner_comm,← mul_assoc,
      mul_inv_cancel₀ hd0.ne',one_mul]
  have e₂ : d^2 ≤ ‖a-y (ν k)‖^2 := pow_le_pow_left₀ hd0.le (nearest_le y a _) 2
  rw [show a-y (ν k) = (a-y i)-w by unfold w; abel,norm_sub_sq_real (a-y i) w,e₁] at e₂
  have e₃ : ‖w‖^2 ≤ 102/100*aLJ^2 := by
    unfold w i; linarith only [(abs_le.mp (h.len k)).2]
  have e₄ := mul_le_mul hd.le hw (by positivity) hd0.le
  change d^2 ≤ d^2 - _ + _ at e₂
  linarith only [e₂,e₃,e₄,sq_pos_of_pos ha]

def Buffered (K : I → Prop) (y : I → Plane) : Prop :=
  ∀ i, ¬K i → ∀ j, ‖y j-y i‖ ≤ 2*aLJ → Hexagonal (1/50) y j

omit [Fintype I] [Nonempty I] in
lemma Buffered.center (h : Buffered K y) (hi : ¬K i) : Hexagonal (1/50) y i :=
  h i hi i (by rw [sub_self,norm_zero]; linarith [aLJ_pos])

lemma neighbor (h : Buffered K y) (ha : ¬K (nearest y a)) (hab : ‖a-b‖ ≤ aLJ/100) :
    ‖y (nearest y b)-y (nearest y a)‖ ≤ 13/10*aLJ := by
  have hh := h.center ha
  have hd := free_distance hh
  have h1 := norm_sub_le_norm_sub_add_norm_sub b a (y (nearest y a))
  rw [norm_sub_rev b a] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub (y (nearest y b)) b (y (nearest y a))
  rw [norm_sub_rev _ b] at h2
  have h3 : ‖y (nearest y b)-y (nearest y a)‖ ≤ 14/10*aLJ :=
    by linarith [nearest_le y b (nearest y a),aLJ_pos]
  obtain ⟨ν,hν⟩ := hh
  exact le_of_not_gt fun ht => h3.not_gt (Labels.gap hν le_rfl (fun k =>
    h _ ha _ ((hν.norm_le le_rfl k).trans (by linarith [aLJ_pos]))) ht)

def short (y u : I → Plane) (i j : I) :=
  if ‖y j-y i‖ ≤ 13/10*aLJ then ‖u j-u i‖^2 else 0

def shortSq (y u : I → Plane) := ∑ i, ∑ j, short y u i j

omit [Fintype I] [Nonempty I] in
lemma short_nn (y u : I → Plane) (i j : I) : 0 ≤ short y u i j := by
  unfold short; split <;> positivity

omit [Nonempty I] in
lemma shortSq_nn (y u : I → Plane) : 0 ≤ shortSq y u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => short_nn _ _ _ _

def meshSize := aLJ/100
lemma mesh_pos : 0 < meshSize := div_pos aLJ_pos (by norm_num)
def pos (d : Site) := triPoint meshSize d
def approx (y : I → Plane) (i : I) : Site := (Low.exists_near mesh_pos (y i)).choose

omit [Fintype I] [Nonempty I] in
lemma approx_dist (y : I → Plane) (i : I) : ‖y i-pos (approx y i)‖ ≤ 2/3 * meshSize :=
  (Low.exists_near mesh_pos (y i)).choose_spec

omit [Fintype I] [Nonempty I] in
lemma approx_injective (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) : Injective (approx y) := by
  intro i j he
  have hi := approx_dist y i
  rw [he] at hi
  have h := norm_sub_le_norm_sub_add_norm_sub (y i) (pos (approx y j)) (y j)
  rw [norm_sub_rev (pos (approx y j)) (y j)] at h
  by_contra hne
  have hj := approx_dist y j
  unfold meshSize at hi hj
  linarith [hs _ _ hne,aLJ_pos]

lemma nearest_approx (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (i) :
    nearest y (pos (approx y i)) = i := by
  let p := pos (approx y i)
  have hi := approx_dist y i
  rw [norm_sub_rev] at hi
  have h := norm_sub_le_norm_sub_add_norm_sub (y (nearest y p)) p (y i)
  rw [norm_sub_rev _ p] at h
  by_contra ne
  unfold meshSize at hi
  change ‖p-y i‖ ≤ _ at hi
  linarith only [hi,h,hs (nearest y p) i ne,nearest_le y p i,aLJ_pos]

def sample (y u : I → Plane) (p : Site) := u (nearest y (pos p))

lemma sample_support (h : Buffered K y) (hu : Locked K u) {p : Site}
    (hp : sample y u p ≠ 0) : ‖pos p-y (nearest y (pos p))‖ ≤ 67/100*aLJ :=
  free_distance (h.center (fun he => hp (hu _ he)))

lemma sample_pair (h : Buffered K y) (hu : Locked K u) {p r : Site}
    (hp : sample y u p ≠ sample y u r) (hd : ‖pos p-pos r‖ ≤ meshSize) :
    ‖pos p-y (nearest y (pos p))‖ ≤ aLJ ∧
    ‖y (nearest y (pos r))-y (nearest y (pos p))‖ ≤ 13/10*aLJ := by
  by_cases hi : K (nearest y (pos p))
  · have hj : ¬K (nearest y (pos r)) := fun hj => hp ((hu _ hi).trans (hu _ hj).symm)
    have he := neighbor h hj (a := pos r) (b := pos p) (by rw [norm_sub_rev]; exact hd)
    rw [norm_sub_rev] at he
    refine ⟨(nearest_le y _ (nearest y (pos r))).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (pos r) _).trans ?_),he⟩
    unfold meshSize at hd
    linarith [free_distance (h.center hj),aLJ_pos]
  exact ⟨(free_distance (h.center hi)).trans (by linarith [aLJ_pos]),neighbor h hi hd⟩

end LJ.Exp.Deformation
