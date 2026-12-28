import LJExp.Labels.Mean

/-! # Removing the second marked set before the vibrational integral

`Kept t x` is selected using the sample, not by retesting the mean.
Every free particle remains. The reduced mean is separated and its
near-free stars agree with the corresponding stars of the full mean.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop} {τ t q R ε C B : ℝ}
  {x y : ι → Plane} {w : Bits}

abbrev Kept (t : ℝ) (x : ι → Plane) := {i // Hexagonal t x i}

def restrictTo (t : ℝ) (x y : ι → Plane) : Kept t x → Plane := fun i => y i.1

lemma kept_of_near (h : Parameters τ t q R ε) (hk : K = border τ R x)
    {i : ι} (hi : near x K R i) : Hexagonal t x i := by
  subst K
  obtain ⟨ν,hν⟩ := star_near le_rfl hi
  exact ⟨ν,relax hν h.small⟩

lemma free_kept (h : Parameters τ t q R ε) (hk : K = border τ R x)
    {i : ι} (hi : ¬K i) : Hexagonal t x i :=
  kept_of_near h hk (center_near hi (by linarith [h.radius]))

lemma kept_separated (h : Parameters τ t q R ε) (he : Relative ε x y)
    (i j : Kept t x) (hne : i ≠ j) : aLJ/2 ≤ ‖y i.val - y j.val‖ := by
  obtain ⟨ν,hν⟩ := j.2
  have h1 := sep hν h.middle (show i.1 ≠ j.1 from fun e => hne (Subtype.ext e))
  linarith [he.lower j.1 i.1, aLJ_pos,
    mul_le_mul_of_nonneg_right h.upper (norm_nonneg (x i.1-x j.1))]

lemma kept_star (i : Kept t x) {ν : Fin 6 → ι} (hy : Local.HexAt q y i.1 ν)
    (hn : ∀ k, Hexagonal t x (ν k)) :
    Local.HexAt q (restrictTo t x y) i (fun k => ⟨ν k,hn k⟩) where
  ne k he := hy.ne k (congrArg Subtype.val he)
  cover j hj hd := by
    obtain ⟨k,hk⟩ := hy.cover j.1 (fun e => hj (Subtype.ext e)) hd
    exact ⟨k,Subtype.ext hk⟩
  len := hy.len
  side := hy.side
  ccw := hy.ccw

variable [Fintype ι]

theorem AtMean.trim_star (hm : AtMean K τ t q R ε C B w x y)
    (h : Parameters τ t q R ε) (hk : K = border τ R x)
    (i : Kept t x) (hi : near y K (R/3) i.1) {ν : Fin 6 → ι}
    (hν : Local.HexAt q y i.1 ν) :
    ∃ μ, Local.HexAt q (restrictTo t x y) i μ ∧ ∀ k, (μ k).1 = ν k := by
  obtain ⟨j,hj,hd⟩ := hi
  have hn (k) : Hexagonal t x (ν k) := by
    apply kept_of_near h hk
    refine ⟨j,hj,?_⟩
    have h1 := norm_sub_le_norm_sub_add_norm_sub (y (ν k)) (y i.1) (y j)
    linarith [hm.forward.lower j (ν k), hν.norm_le h.test k, aLJ_pos,
      mul_le_mul_of_nonneg_right h.upper (norm_nonneg (x (ν k)-x j)),
      mul_le_mul_of_nonneg_right h.radius aLJ_pos.le]
  exact ⟨_,kept_star i hν hn,fun _ => rfl⟩

theorem AtMean.trim_clean (hm : AtMean K τ t q R ε C B w x y)
    (h : Parameters τ t q R ε) (hk : K = border τ R x)
    (i : Kept t x) (hi : near y K (R/3) i.1) : Hexagonal q (restrictTo t x y) i := by
  obtain ⟨ν,hν⟩ := hm.clean _ hi
  obtain ⟨μ,hμ,_⟩ := hm.trim_star h hk i hi hν
  exact ⟨μ,hμ⟩

lemma kept_same (h : Parameters τ t q R ε) (hx : Labelled K τ t R ε w x)
    (hy : Labelled K τ t R ε w y) (i : ι) : Hexagonal t x i ↔ Hexagonal t y i := by
  by_cases hi : K i
  · have he := congrArg Prod.snd (congrFun (hx.marks_eq hy h) ⟨i,hi⟩)
    simpa [marks] using he
  · exact iff_of_true (free_kept h hx.border_eq hi) (free_kept h hy.border_eq hi)

lemma deletion_loss (i : Kept t x)
    (hs : ∀ j, ‖y j-y i.1‖ ≤ 13/10*aLJ → Hexagonal t x j) :
    deviation q (restrictTo t x y) i ^ 2 ≤ deviation q y i.1 ^ 2 := by
  by_cases he : Hexagonal q (restrictTo t x y) i
  swap
  · rw [deviation_bad he]; simpa using sq_nonneg (deviation q y i.1)
  obtain ⟨ν,hν⟩ := he
  apply pow_le_pow_left₀ (deviation_spec hν).2.tau_nonneg _ 2
  have hn : (tests q (restrictTo t x y) i).Nonempty :=
    ⟨(ν,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hν⟩⟩
  rw [deviation,dite_eq_left hn,Finset.sup'_le_iff]
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have h' : Local.HexAt q y i.1 (fun k => (p.1 k).1) := by
    refine ⟨fun k e => h.ne k (Subtype.ext e),fun j hj hd => ?_,h.len,h.side,h.ccw⟩
    obtain ⟨k,hk⟩ := h.cover ⟨j,hs j hd⟩ (fun e => hj (congrArg Subtype.val e)) hd
    exact ⟨k,congrArg Subtype.val hk⟩
  have h1 := (deviation_spec h').2
  exact (div_le_iff₀ (pow_pos aLJ_pos 2)).mpr (max_le (h1.len p.2) (h1.side p.2))

/-- Deletion can add at most `39 q²` of strain per removed particle.
The packing is in the mean coordinates; the deletion list comes from `x`. -/
theorem trim_strain (h : Parameters τ t q R ε) (he : Relative ε x y) :
    strain q (restrictTo t x y) ≤ strain q y + 39*q^2*failures t x := by
  let touch (i : Kept t x) := ∃ j, ¬ Hexagonal t x j ∧ ‖y j-y i.1‖ ≤ 13/10*aLJ
  let A := Finset.univ.filter (fun i => ¬Hexagonal t x i)
  let T := Finset.univ.filter touch
  have ha := aLJ_pos
  have hc : (T.card : ℝ) ≤ 39 * failures t x := by
    have hs : Local.Sep (aLJ/2) (restrictTo t x y) T := fun i _ j _ => kept_separated h he i j
    have h1 := Exp.Finite.pack_union T _ (by positivity) hs (by positivity : 0 ≤ 13/10*aLJ) A y
      (by
        intro i hi
        obtain ⟨j,hj,hd⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,by rw [norm_sub_rev]; exact hd⟩)
    have h2 : 2*(13/10*aLJ)/(aLJ/2) = 26/5 := by field_simp; ring
    rw [h2] at h1
    rw [failures,Nat.card_eq_fintype_card,Fintype.card_subtype]
    change _ ≤ 39*(A.card:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) A.card]
  have h1 (i : Kept t x) : deviation q (restrictTo t x y) i ^ 2 ≤
      deviation q y i.1 ^ 2 + if touch i then q^2 else 0 := by
    split
    · by_cases hh : Hexagonal q (restrictTo t x y) i
      · obtain ⟨_,hf⟩ := hh
        obtain ⟨h1,h2⟩ := deviation_spec hf
        exact (pow_le_pow_left₀ h2.tau_nonneg h1 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [deviation_bad hh,zero_pow (by decide : 2 ≠ 0)]; positivity
    · rename_i hn
      rw [add_zero]
      exact deletion_loss i fun j hd => by_contra fun hj => hn ⟨j,hj,hd⟩
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h2
  apply h2.trans
  refine add_le_add ?_ (by linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg q)])
  unfold strain
  rw [← Fintype.sum_subtype_add_sum_subtype (Hexagonal t x)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end LJ.Exp.Labels
