import LJExp.Labels.Decode
import LJExp.Labels.Area

/-! # From one-step errors to all-pair relative errors

Use a quantitative version of `LJ.Local.HexAt.closer`. A shortest violating
pair cannot have a free endpoint, since one step towards the other endpoint
reduces the distance by at least one fifth of the spacing.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop} {x y : ι → Plane} {τ ε : ℝ}
  {ν : Fin 6 → ι} {i j : ι} {f : Flip ι}

lemma towards (h : Local.HexAt τ x i ν) (ht : τ ≤ 1/50) (hj : j ≠ i) :
    ∃ k, ‖x j-x (ν k)‖^2 ≤ ‖x j-x i‖^2 + 1021/1000*aLJ^2 -
      3/2 * ‖x j-x i‖ * aLJ := by
  have ha := aLJ_pos
  let d := ‖x j - x i‖
  have hd : 0 < d := lt_of_lt_of_le (by positivity : 0 < 98/100*aLJ) (sep h ht hj)
  let v := d⁻¹ • (x j - x i)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
    exact inv_mul_cancel₀ hd.ne'
  obtain ⟨Q,hQ⟩ := (relax h ht).near_frame
  obtain ⟨p,hp,hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map,hv])
  obtain ⟨k,rfl⟩ := eu_surj p hp
  have hi : Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (Q (ev (eu k))) v := by
    have h1 := Q.inner_map_map (ev (eu k)) (Q.symm v)
    rw [Q.apply_symm_apply] at h1
    rwa [h1]
  let w := x (ν k)-x i
  have hw : 3/4*aLJ ≤ inner ℝ w v := by
    have h1 := abs_real_inner_le_norm (w - Q (ev (eu k))) v
    rw [hv,mul_one,inner_sub_left] at h1
    have hs : 17/10 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [(abs_le.mp (h1.trans (hQ k))).1, mul_le_mul_of_nonneg_right hs ha.le]
  have e : inner ℝ (x j - x i) w = d * inner ℝ w v := by
    unfold v
    rw [real_inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hw' : ‖w‖^2 ≤ 102/100*aLJ^2 := by
    unfold w; linarith [(abs_le.mp ((relax h ht).len k)).2]
  refine ⟨k, ?_⟩
  rw [show x j - x (ν k) = (x j-x i)-w by unfold w; abel,norm_sub_sq_real,e]
  change _ ≤ d^2 + _ - 3/2*d*aLJ
  change d^2 - _ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hw hd.le, sq_nonneg aLJ]

lemma short_step (h : Local.HexAt τ x i ν) (ht : τ ≤ 1/50) (hj : j ≠ i) :
    ∃ k, ‖x j - x (ν k)‖ + aLJ/5 ≤ ‖x j - x i‖ := by
  obtain ⟨k,hk⟩ := towards h ht hj
  have h1 := sep h ht hj
  have ha := aLJ_pos
  refine ⟨k, (le_sub_iff_add_le.mp (le_of_sq_le_sq ?_ (by linarith)))⟩
  nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]

lemma gap (h : Local.HexAt τ x i ν) (ht : τ ≤ 1/50)
    (hn : ∀ k, Hexagonal τ x (ν k)) (hij : 13/10*aLJ < ‖x j - x i‖) :
    14/10*aLJ < ‖x j - x i‖ := by
  have ha := aLJ_pos
  have hne : j ≠ i := by rintro rfl; rw [sub_self,norm_zero] at hij; linarith
  obtain ⟨k,hk⟩ := towards h ht hne
  have hn' : j ≠ ν k := by rintro rfl; linarith [h.norm_le ht k]
  obtain ⟨_, hh⟩ := hn k
  by_contra! he
  have h1 := hh.le_dist ht hn'
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (x j-x i)),
    mul_le_mul_of_nonneg_right hij.le ha.le]

def Relative (ε : ℝ) (x y : ι → Plane) := ∀ i j,
  ‖(y j-x j)-(y i-x i)‖ ≤ ε * ‖x j-x i‖

lemma Relative.reverse (h : Relative ε x y) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Relative (ε / (1-ε)) y x := by
  intro i j
  have he : (x j-y j)-(x i-y i) = -((y j-x j)-(y i-x i)) := by abel
  have hd := norm_sub_norm_le (x j-x i) (y j-y i)
  rw [norm_sub_rev (x j-x i), show y j-y i-(x j-x i) = (y j-x j)-(y i-x i) by abel] at hd
  rw [he,norm_neg,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  linarith [h i j,mul_le_mul_of_nonneg_left hd h0]

variable [Fintype ι]

theorem relative (ht : τ ≤ 1/50) (hx : Fits K f τ x) (he : 0 ≤ ε)
    (hk : ∀ i, K i → y i = x i)
    (hs : ∀ i, ¬K i → ∀ k, ‖edge f y (i,k) - edge f x (i,k)‖ ≤ ε*(aLJ/5)) :
    Relative ε x y := by
  let bad (p : ι × ι) := ε*‖x p.2-x p.1‖ < ‖(y p.2-x p.2)-(y p.1-x p.1)‖
  let d (p : ι × ι) := ‖x p.2-x p.1‖
  let T := Finset.univ.filter bad
  have sub (p : ι × ι) (h : bad p) : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have step (i j) (hi : ¬ K i) (h : bad (i,j)) (hm : ∀ p ∈ T, d (i,j) ≤ d p) : False := by
    have hji : j ≠ i := by rintro rfl; simp [bad] at h
    obtain ⟨k,hk'⟩ := short_step (hx i (Or.inl hi)) ht hji
    let l := nb f i k
    have hd : ‖x j - x l‖ + aLJ/5 ≤ ‖x j - x i‖ := hk'
    have hn : ¬ bad (l,j) := by
      intro hb
      have : ‖x j-x i‖ ≤ ‖x j-x l‖ := hm (l,j) (sub (l,j) hb)
      linarith [aLJ_pos]
    have h1 : ‖(y j-x j)-(y l-x l)‖ ≤ ε * ‖x j-x l‖ := not_lt.mp hn
    have h2 := hs i hi k
    change ‖(y l-y i)-(x l-x i)‖ ≤ _ at h2
    rw [sub_sub_sub_comm] at h2
    change ε*‖x j-x i‖ < ‖(y j-x j)-(y i-x i)‖ at h
    linarith [mul_le_mul_of_nonneg_left hd he,
      norm_sub_le_norm_sub_add_norm_sub (y j-x j) (y l-x l) (y i-x i)]
  intro i j
  by_contra! hc
  obtain ⟨⟨a,b⟩,ha,hm⟩ := T.exists_min_image d ⟨(i,j),sub (i,j) hc⟩
  have h := (Finset.mem_filter.mp ha).2
  by_cases hka : K a
  · by_cases hkb : K b
    · simp only [bad,hk _ hka,hk _ hkb,sub_self,norm_zero] at h
      exact h.not_ge (mul_nonneg he (norm_nonneg _))
    · apply step b a hkb
      · change ε*‖x a-x b‖ < ‖(y a-x a)-(y b-x b)‖
        rw [norm_sub_rev, norm_sub_rev (y a-x a)]; exact h
      · intro p hp
        change ‖x a-x b‖ ≤ _
        rw [norm_sub_rev]; exact hm p hp
  · exact step a b hka h hm

/-- The free factorial: a relative-error class contains at most one ordering
of a configuration once the fixed particles have been ordered. -/
theorem perm_unique (ht : τ ≤ 1/50) (hx : Fits K f τ x) (he : ε ≤ 1/4)
    {σ : Equiv.Perm ι} (hσ : Fixes K σ) (h : Relative ε x (x ∘ σ)) : σ = Equiv.refl _ := by
  let T := Finset.univ.filter fun i => σ i ≠ i
  ext i
  change σ i = i
  by_contra hi
  obtain ⟨j,hj,hm⟩ := T.exists_max_image (fun i => x i 1)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hne := (Finset.mem_filter.mp hj).2
  have hg := hx j (Or.inl (fun hk => hne (hσ j hk)))
  obtain ⟨k,hk,_⟩ := (relax hg ht).two_up
  have h0 : σ (nb f j k) = nb f j k := by
    by_contra he'
    exact hk.not_ge (hm (nb f j k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩))
  have h1 := h j (nb f j k)
  simp only [comp_apply,h0,sub_self,zero_sub,norm_neg] at h1
  apply hne
  refine unique_near hg ht (h1.trans ?_)
  linarith [hg.norm_le ht k,aLJ_pos,mul_le_mul_of_nonneg_right he (norm_nonneg (x (nb f j k)-x j))]

end LJ.Exp.Labels
