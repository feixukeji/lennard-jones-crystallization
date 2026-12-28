import LJLocal.RegularLat
import LJLocal.VolGen
import LJLocal.VolPer
import LJExp.Finite.Boundary

/-! # Fixed particles and the geometry of the free stars

Use the coordinates of `Local.HexAt`, so the unit length is `aLJ`.
For a physical spacing `ℓ` these are the coordinates `Gen.resc ℓ x`.
-/

open Function Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

abbrev Fan (ι : Type) := ι → Fin 6 → ι
abbrev Flag (ι : Type) := ι × Fin 6

variable {ι : Type} {x : ι → Plane} {i j l : ι} {τ q R : ℝ} {ν : Fin 6 → ι}

lemma relax (h : Local.HexAt τ x i ν) (hq : τ ≤ q) : Local.HexAt q x i ν where
  ne := h.ne
  cover := h.cover
  len k := (h.len k).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  side k := (h.side k).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  ccw := h.ccw

def border (τ R : ℝ) (x : ι → Plane) (i : ι) :=
  ∃ j, ¬ Hexagonal τ x j ∧ ‖x i - x j‖ ≤ R * aLJ

def near (x : ι → Plane) (K : ι → Prop) (d : ℝ) (i : ι) :=
  ∃ j, ¬K j ∧ ‖x i - x j‖ ≤ d * aLJ

lemma star_near {d : ℝ} (hd : d ≤ R) (h : near x (border τ R x) d i) : Hexagonal τ x i := by
  obtain ⟨j,hj,hij⟩ := h
  by_contra hi
  exact hj ⟨i,hi,by rw [norm_sub_rev]; exact hij.trans (mul_le_mul_of_nonneg_right hd aLJ_pos.le)⟩

lemma center_near {K : ι → Prop} (hi : ¬ K i) {d : ℝ} (hd : 0 ≤ d) : near x K d i :=
  ⟨i, hi, by rw [sub_self,norm_zero]; exact mul_nonneg hd aLJ_pos.le⟩

lemma near.extend {K : ι → Prop} {d d' : ℝ} (h : near x K d i)
    (hd : d + 101/100 ≤ d') (hij : ‖x j - x i‖ ≤ 101/100*aLJ) : near x K d' j := by
  obtain ⟨k,hk,hik⟩ := h
  exact ⟨k,hk,(norm_sub_le_norm_sub_add_norm_sub _ (x i) _).trans (by
    linarith [mul_le_mul_of_nonneg_right hd aLJ_pos.le])⟩

lemma bad_fixed (hR : 0 ≤ R) (h : ¬ Hexagonal τ x i) : border τ R x i :=
  ⟨i,h,by rw [sub_self,norm_zero]; exact mul_nonneg hR aLJ_pos.le⟩

lemma sep (h : Local.HexAt τ x i ν) (ht : τ ≤ 1/50) (hj : j ≠ i) :
    98/100*aLJ ≤ ‖x j-x i‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]; linarith [h.le_dist ht hj, sq_nonneg aLJ]

lemma unique_near (h : Local.HexAt τ x i ν) (ht : τ ≤ 1/50)
    (hd : ‖x j - x i‖ ≤ aLJ / 2) : j = i := by
  by_contra he
  linarith [sep h ht he, aLJ_pos]

variable [Fintype ι]

theorem bad_exists [Nonempty ι] (ht : τ ≤ 1/50) (x : ι → Plane) :
    ∃ i, ¬ Hexagonal τ x i := by
  obtain ⟨i,_,h⟩ := Finset.univ.exists_max_image (fun i => x i 1) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rintro ⟨ν,hν⟩
  obtain ⟨k,hk,_⟩ := (relax hν ht).two_up
  exact hk.not_ge (h _ (Finset.mem_univ _))

theorem border_card (x : ι → Plane) (ht : τ ≤ 1/50) (hR : 0 ≤ R) :
    (Nat.card {i // border τ R x i} : ℝ) ≤
      (1+(1+2*(R*aLJ)/d0)^2) * Nat.card {i // ¬ Hexagonal τ x i} := by
  let B := Finset.univ.filter (fun i => ¬Hexagonal τ x i)
  let G := Finset.univ.filter (fun i => Hexagonal τ x i ∧ border τ R x i)
  have hG : (G.card : ℝ) ≤ B.card * (1+2*(R*aLJ)/d0)^2 := by
    refine Exp.Finite.pack_union G x d0_pos ?_ (mul_nonneg hR aLJ_pos.le) B x ?_
    · intro i _ j hj hij
      obtain ⟨ν,hν⟩ := (Finset.mem_filter.mp hj).2.1
      exact d0_le_iff.mpr (hν.le_dist ht hij)
    · intro i hi
      obtain ⟨j,hj,hd⟩ := (Finset.mem_filter.mp hi).2.2
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hd⟩
  have sub : Finset.univ.filter (border τ R x) ⊆ B ∪ G := by
    intro i hi
    simp only [B,G,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,(Finset.mem_filter.mp hi).2⟩
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at h1
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  unfold B at *
  linarith

omit [Fintype ι] in
lemma two_sides (h : Local.HexAt (1/50) x i ν) (k : Fin 6)
    {μ : Fin 6 → ι} {b : Fin 6} (hμ : Local.HexAt (1/50) x (ν k) μ) (hb : μ b = i)
    (h₁ : Hexagonal (1/50) x (ν (k+1))) (h₂ : Hexagonal (1/50) x (ν (k-1))) :
    μ (b-1) = ν (k+1) ∧ μ (b+1) = ν (k-1) := by
  have ha := aLJ_pos
  have ha' : 6/5*(1/50)*aLJ + 6/5*(1/50)*aLJ ≤ aLJ/2 := by linarith
  constructor
  · obtain ⟨_,hh⟩ := h₁
    apply unique_near hh le_rfl
    have h1 := hμ.step le_rfl (b-1)
    rw [sub_add_cancel, hb] at h1
    have h2 := h.step le_rfl k
    have eq : rot6 (x (μ (b-1)) - x (ν (k+1))) =
        -(x i - x (ν k) - rot6 (x (μ (b-1)) - x (ν k))) -
         rot6 (x (ν (k+1)) - x i - rot6 (x (ν k) - x i)) := by
      rw [map_sub rot6 _ (rot6 _), rot6_rot6]
      simp only [map_sub]; abel
    rw [← rot6.norm_map, eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, rot6.norm_map]; exact (add_le_add h1 h2).trans ha'
  · obtain ⟨_,hh⟩ := h₂
    apply unique_near hh le_rfl
    have h1 := hμ.step le_rfl b
    rw [hb] at h1
    have h2 := h.step le_rfl (k-1)
    rw [sub_add_cancel] at h2
    have eq : x (μ (b+1)) - x (ν (k-1)) =
        (x (μ (b+1)) - x (ν k) - rot6 (x i - x (ν k))) +
        ((x (ν k) - x i - rot6 (x (ν (k-1)) - x i)) -
         rot6 (x (ν k) - x i - rot6 (x (ν (k-1)) - x i))) := by
      rw [map_sub rot6 _ (rot6 _), rot6_rot6]
      simp only [map_sub]; abel
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    have h3 := norm_sub_le (x (ν k) - x i - rot6 (x (ν (k-1)) - x i))
      (rot6 (x (ν k) - x i - rot6 (x (ν (k-1)) - x i)))
    rw [rot6.norm_map] at h3
    linarith

end LJ.Exp.Labels
