import LJExp.Labels.Scale
import LJExp.Statements

/-! # Agreement with the set-valued hexagon test and the twelve errors

On injectively indexed configurations the local test used here is
`LJ.Exp.HexAt`. For the strain, any admissible numbering gives the
same twelve squared-length errors up to cyclic shift.
-/

open Function Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {x : ι → Plane} {ℓ q : ℝ} {i j : ι} {ν μ : Fin 6 → ι}

lemma radius_iff (ha : 0 < ℓ) :
    ‖Gen.resc ℓ x j-Gen.resc ℓ x i‖ ≤ 13/10*aLJ ↔ ‖x j-x i‖ ≤ 13/10*ℓ := by
  rw [resc_norm ha,show 13/10*aLJ = aLJ/ℓ*(13/10*ℓ) by field_simp,
    mul_le_mul_iff_right₀ (div_pos aLJ_pos ha)]

lemma unit_error (ha : 0 < ℓ) (x : ι → Plane) (i j : ι) :
    |‖Gen.resc ℓ x j-Gen.resc ℓ x i‖^2-aLJ^2| = |‖x j-x i‖^2/ℓ^2-1| * aLJ^2 := by
  rw [resc_norm ha,show (aLJ/ℓ*‖x j-x i‖)^2 - aLJ^2 =
    (‖x j-x i‖^2/ℓ^2-1)*aLJ^2 by field_simp,abs_mul,abs_of_nonneg (sq_nonneg aLJ)]

lemma error_iff (ha : 0 < ℓ) :
    |‖Gen.resc ℓ x j-Gen.resc ℓ x i‖^2-aLJ^2| ≤ q*aLJ^2 ↔ |‖x j-x i‖^2/ℓ^2-1| ≤ q := by
  rw [unit_error ha,mul_le_mul_iff_left₀ (pow_pos aLJ_pos 2)]

lemma cross_iff (ha : 0 < ℓ) (x : ι → Plane) (i j k : ι) :
    0 < cross (Gen.resc ℓ x j-Gen.resc ℓ x i) (Gen.resc ℓ x k-Gen.resc ℓ x i) ↔
    0 < cross (x j-x i) (x k-x i) := by
  have e (u v : Plane) : cross ((aLJ/ℓ) • u) ((aLJ/ℓ) • v) = (aLJ/ℓ)^2 * cross u v := by
    simp only [cross,PiLp.smul_apply,smul_eq_mul]; ring
  simp only [Gen.resc,← smul_sub,e,mul_pos_iff_of_pos_left (pow_pos (div_pos aLJ_pos ha) 2)]

theorem hexagonal_iff (ha : 0 < ℓ) (hq : q ≤ 1/50) (hx : Injective x) (i : ι) :
    Hexagonal q (Gen.resc ℓ x) i ↔ Exp.HexAt ℓ q (range x) (x i) := by
  constructor
  · rintro ⟨ν,h⟩
    refine ⟨⟨i,rfl⟩,x ∘ ν,hx.comp (relax h hq).injective',?_,?_,?_,?_⟩
    rotate_left
    · exact fun k => (error_iff (x := x) (i := i) (j := ν k) ha).mp (h.len k)
    · exact fun k => (error_iff (x := x) (i := ν k) (j := ν (k+1)) ha).mp (h.side k)
    · exact fun k => (cross_iff ha x i (ν k) (ν (k+1))).mp (h.ccw k)
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨ν k,rfl⟩,hx.ne (h.ne k),(radius_iff (x := x) (j := ν k) (i := i) ha).mp
        ((h.norm_le hq k).trans (by linarith [aLJ_pos]))⟩
    · rintro ⟨⟨j,rfl⟩,hne,hd⟩
      obtain ⟨k,hk⟩ := h.cover j (fun e => hne (congrArg x e)) ((radius_iff ha).mpr hd)
      exact ⟨k,congrArg x hk⟩
  · rintro ⟨_,v,_,hv,hl,hs,hc⟩
    have hn (k) : v k ∈ nbrs ℓ (range x) (x i) := by rw [← hv]; exact ⟨k,rfl⟩
    choose ν hν using fun k => (hn k).1
    refine ⟨ν, fun k e => (hn k).2.1 ((hν k).symm.trans (congrArg x e)),
      fun j hj hd => ?_,fun k => (error_iff ha).mpr ?_,fun k => (error_iff ha).mpr ?_,
      fun k => (cross_iff ha _ _ _ _).mpr ?_⟩
    · have hj' : x j ∈ nbrs ℓ (range x) (x i) :=
        ⟨mem_range_self _,hx.ne hj,(radius_iff ha).mp hd⟩
      rw [← hv] at hj'
      obtain ⟨k,hk⟩ := hj'
      exact ⟨k,hx ((hν k).trans hk)⟩
    · rw [hν]; exact hl _
    · rw [hν,hν]; exact hs _
    · rw [hν,hν]; exact hc _

lemma rim_separation (h : Local.HexAt q x i ν) (hq : q ≤ 1/50) (k l : Fin 6)
    (hd : ‖x (ν k)-x (ν l)‖ ≤ aLJ/2) : k = l := by
  obtain ⟨Q,hQ⟩ := (relax h hq).near_frame
  have h1 : ‖ev (eu k-eu l)‖ < aLJ := by
    have eq : Q (ev (eu k-eu l)) = (x (ν k)-x (ν l)) +
        ((x (ν l)-x i-Q (ev (eu l))) - (x (ν k)-x i-Q (ev (eu k)))) := by
      rw [show ev (eu k-eu l) = ev (eu k)-ev (eu l) from (triPoint_sub aLJ _ _).symm,map_sub]
      abel
    rw [← Q.norm_map,eq]
    refine (norm_add_le _ _).trans_lt ?_
    have h2 := norm_sub_le (x (ν l)-x i-Q (ev (eu l))) (x (ν k)-x i-Q (ev (eu k)))
    linarith [hQ k,hQ l,aLJ_pos]
  have h2 : eu k-eu l = 0 := by
    by_contra hn
    exact h1.not_ge (norm_triPoint_ge aLJ_pos ⟨_,hn⟩)
  exact (by decide : ∀ k l : Fin 6, eu k-eu l = 0 → k = l) k l h2

lemma match_corner (h : Local.HexAt q x i ν) (h' : Local.HexAt q x i μ)
    (hq : q ≤ 1/50) (k : Fin 6) :
    ∃ l, μ k = ν l ∧ μ (k+1) = ν (l+1) := by
  have e (j) := h.cover (μ j) (h'.ne j) ((h'.norm_le hq _).trans (by linarith [aLJ_pos]))
  obtain ⟨l,hl⟩ := e k
  obtain ⟨r,hr⟩ := e (k+1)
  refine ⟨l,hl.symm,hr.symm.trans (congrArg ν (rim_separation h hq r (l+1) ?_))⟩
  have h1 := (relax h' hq).step le_rfl k
  rw [← hl,← hr] at h1
  have h2 := (relax h hq).step le_rfl l
  have h3 := norm_sub_le (x (ν r)-x i-rot6 (x (ν l)-x i))
    (x (ν (l+1))-x i-rot6 (x (ν l)-x i))
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h3
  linarith [aLJ_pos]

variable [Fintype ι]

theorem twelve_errors (ha : 0 < ℓ) (hq : q ≤ 1/50)
    (h : Local.HexAt q (Gen.resc ℓ x) i ν) :
    deviation q (Gen.resc ℓ x) i = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 6 => max |‖x (ν k)-x i‖^2/ℓ^2-1|
        |‖x (ν (k+1))-x (ν k)‖^2/ℓ^2-1|) := by
  have mem (k) : (ν,k) ∈ tests q (Gen.resc ℓ x) i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hn : (tests q (Gen.resc ℓ x) i).Nonempty := ⟨_,mem 0⟩
  have eq (k) : error (Gen.resc ℓ x) i (ν,k) = max |‖x (ν k)-x i‖^2/ℓ^2-1|
      |‖x (ν (k+1))-x (ν k)‖^2/ℓ^2-1| := by
    have hm : Monotone (fun t : ℝ => t*aLJ^2) :=
      fun _ _ e => mul_le_mul_of_nonneg_right e (sq_nonneg _)
    simp only [error,unit_error ha]
    rw [div_eq_iff (pow_pos aLJ_pos 2).ne']
    exact hm.map_max.symm
  simp_rw [← eq]
  rw [deviation,dite_eq_left hn]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p hp
    obtain ⟨l,e1,e2⟩ := match_corner h (Finset.mem_filter.mp hp).2 hq p.2
    have he : error (Gen.resc ℓ x) i p = error (Gen.resc ℓ x) i (ν,l) := by
      unfold error; rw [e1,e2]
    rw [he]
    exact Finset.le_sup' (fun k => error (Gen.resc ℓ x) i (ν,k)) (Finset.mem_univ l)
  · rw [Finset.sup'_le_iff]
    exact fun k _ => Finset.le_sup' _ (mem k)

end LJ.Exp.Labels
