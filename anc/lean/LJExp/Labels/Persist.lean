import LJExp.Labels.Relative

/-! # Persistence of the stars and the failure marks at the mean -/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop} {x y : ι → Plane} {τ q ε R : ℝ}
  {i j : ι} {ν : Fin 6 → ι}

lemma Relative.bond (h : Relative ε x y) (i j : ι) :
    ‖(y j-y i)-(x j-x i)‖ ≤ ε * ‖x j-x i‖ := by
  rw [sub_sub_sub_comm]; exact h i j

lemma Relative.lower (h : Relative ε x y) (i j : ι) :
    (1-ε)*‖x j-x i‖ ≤ ‖y j-y i‖ := by
  have hd := norm_sub_norm_le (x j-x i) (y j-y i)
  rw [norm_sub_rev (x j-x i)] at hd
  linarith [h.bond i j]

lemma new_length {u v : Plane} (ht : τ ≤ 1/50) (hε : ε ≤ 1/100)
    (hq : τ + 5*ε ≤ q) (hu : |‖u‖^2-aLJ^2| ≤ τ*aLJ^2) (hd : ‖v-u‖ ≤ ε*‖u‖) :
    |‖v‖^2-aLJ^2| ≤ q*aLJ^2 := by
  have ha := aLJ_pos
  have a := abs_le.mp hu
  have h1 : ‖u‖ ≤ 11/10*aLJ := le_of_sq_le_sq (by
    nlinarith [a.2,mul_le_mul_of_nonneg_right ht (sq_nonneg aLJ)]) (by positivity)
  have h2 := norm_sub_norm_le v u
  have h3 := norm_sub_norm_le u v
  rw [norm_sub_rev] at h3
  have h4 : ‖v‖ + ‖u‖ ≤ 3*aLJ := by
    linarith [mul_le_mul_of_nonneg_right hε (norm_nonneg u)]
  have h5 : (‖v‖+‖u‖)*‖u‖ ≤ 5*aLJ^2 := by
    nlinarith [mul_le_mul h4 h1 (norm_nonneg _) (by positivity : 0 ≤ 3*aLJ)]
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) (by
    by_contra! hc
    have hz := le_antisymm hc (norm_nonneg _)
    rw [hz] at a
    nlinarith [a.1,mul_le_mul_of_nonneg_right ht (sq_nonneg aLJ)])
  have h6 := mul_le_mul_of_nonneg_left h5 he
  have h7 := mul_le_mul_of_nonneg_right hq (sq_nonneg aLJ)
  have hn := add_nonneg (norm_nonneg v) (norm_nonneg u)
  rw [abs_le]
  constructor
  · linarith [a.1,mul_le_mul_of_nonneg_right (h3.trans hd) hn]
  · linarith [a.2,mul_le_mul_of_nonneg_right (h2.trans hd) hn]

lemma orientation {u v : Plane} (hu : |‖u‖^2-aLJ^2| ≤ 1/50*aLJ^2)
    (hv : |‖v‖^2-aLJ^2| ≤ 1/50*aLJ^2) (hd : ‖v-rot6 u‖ ≤ aLJ/4) :
    0 < cross u v := by
  have h1 := norm_sub_sq_real v (rot6 u)
  rw [rot6.norm_map, inner_rot6] at h1
  by_contra! h
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) h
  have ha := aLJ_pos
  nlinarith [(abs_le.mp hu).1,(abs_le.mp hv).1,norm_sub_sq_real u v,sq_nonneg ‖u-v‖,
    pow_le_pow_left₀ (norm_nonneg _) hd 2]

lemma persist (h : Local.HexAt τ x i ν) (hn : ∀ k, Hexagonal τ x (ν k))
    (ht : τ ≤ 1/50) (hε : ε ≤ 1/100) (hq : τ + 5*ε ≤ q) (hq' : q ≤ 1/50)
    (he : Relative ε x y) : Local.HexAt q y i ν := by
  have len (k) := new_length ht hε hq (h.len k) (he.bond _ _)
  refine ⟨h.ne,fun j hj hd => ?_,len,fun k => new_length ht hε hq (h.side k) (he.bond _ _),
    fun k => ?_⟩
  · apply h.cover _ hj
    by_contra! h'
    linarith [gap h ht hn h',he.lower i j,mul_le_mul_of_nonneg_right hε (norm_nonneg (x j-x i)),
      aLJ_pos]
  · have hu (l) := (len l).trans (mul_le_mul_of_nonneg_right hq' (sq_nonneg _))
    apply orientation (hu k) (hu (k+1))
    have hb (l) : ‖(y (ν l)-y i)-(x (ν l)-x i)‖ ≤ aLJ/50 := by
      linarith [he.bond i (ν l),mul_le_mul_of_nonneg_right hε (norm_nonneg (x (ν l)-x i)),
        h.norm_le ht l,aLJ_pos]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (y (ν (k+1))-y i) (x (ν (k+1))-x i)
      (rot6 (y (ν k)-y i))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (x (ν (k+1))-x i) (rot6 (x (ν k)-x i))
      (rot6 (y (ν k)-y i))
    rw [← map_sub,rot6.norm_map,norm_sub_rev (x (ν k)-x i)] at h2
    linarith [hb k,hb (k+1),(relax h ht).step le_rfl k,aLJ_pos]

lemma near_persist (hk : K = border τ R x) (hR : 10 ≤ R)
    (ht : τ ≤ 1/50) (hε : ε ≤ 1/100) (hq : τ + 5*ε ≤ q) (hq' : q ≤ 1/50)
    (he : Relative ε x y) (hi : near x K (R/2) i) (h : Local.HexAt τ x i ν) :
    Local.HexAt q y i ν := by
  subst K
  exact persist h (fun k => star_near le_rfl (hi.extend (by linarith) (h.norm_le ht k)))
    ht hε hq hq' he

lemma near_mean (hk : K = border τ R x) (hR : 10 ≤ R)
    (ht : τ ≤ 1/50) (hε : ε ≤ 1/100) (hq : τ + 5*ε ≤ q) (hq' : q ≤ 1/50)
    (he : Relative ε x y) (hi : near y K (R/3) i) : Hexagonal q y i := by
  obtain ⟨j,hj,hd⟩ := hi
  have h : near x K (R/2) i := ⟨j,hj, by
    linarith [he.lower j i,mul_le_mul_of_nonneg_right hε (norm_nonneg (x i-x j)),
      mul_le_mul_of_nonneg_right hR aLJ_pos.le,aLJ_pos]⟩
  obtain ⟨ν,hν⟩ := star_near (by linarith : R/2 ≤ R) (hk ▸ h : near x (border τ R x) (R/2) i)
  exact ⟨ν,near_persist hk hR ht hε hq hq' he h hν⟩

lemma marked_failure {t : ℝ} (hk : K = border τ R x) (hR : 10 ≤ R)
    (ht : τ ≤ t) (ht' : t ≤ 1/50) (hε : ε ≤ 1/100) (he : Relative ε x y)
    (hf : ∀ j, K j → y j = x j) (hb : ¬ Hexagonal t x i) : ¬ Hexagonal t y i := by
  have hb' : ¬ Hexagonal τ x i := fun ⟨ν,h⟩ => hb ⟨ν,relax h ht⟩
  have fix (j) (hd : ‖x j-x i‖ ≤ 2*aLJ) : y j = x j :=
    hf j (by rw [hk]; exact ⟨i,hb',by linarith [mul_le_mul_of_nonneg_right hR aLJ_pos.le,aLJ_pos]⟩)
  have fi := fix i (by simp [aLJ_pos.le])
  rintro ⟨ν,h⟩
  have fn' (k) : y (ν k) = x (ν k) := fix _ (by
    linarith [he.lower i (ν k),h.norm_le ht' k,aLJ_pos,
      mul_le_mul_of_nonneg_right hε (norm_nonneg (x (ν k)-x i))])
  refine hb ⟨ν,h.ne,fun j hj hd => ?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · apply h.cover _ hj
    rwa [fi,fix j (by linarith [aLJ_pos])]
  · simpa only [fn',fi] using h.len k
  · simpa only [fn'] using h.side k
  · simpa only [fn',fi] using h.ccw k

variable [Fintype ι] {P : Measure (ι → Plane)} [IsProbabilityMeasure P]

lemma relative_mean (hi : Integrable id P) (h : ∀ᵐ y ∂P, Relative ε x y) :
    Relative ε x (∫ y, y ∂P) := by
  intro i j
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Plane) j) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Plane) i)
  have hL : Integrable (fun y => L y) P := L.integrable_comp hi
  have h1 : (∫ y, L y ∂P) = L (∫ y, y ∂P) := L.integral_comp_comm hi
  have h2 := norm_integral_le_of_norm_le_const (f := fun y => L y - L x)
    (h.mono fun _ hy => hy.bond i j)
  rw [integral_sub hL (integrable_const _),integral_const,probReal_univ,one_smul,mul_one,h1] at h2
  rw [sub_sub_sub_comm]; exact h2

lemma fixed_mean (hi : Integrable id P) (h : ∀ᵐ y ∂P, y i = x i) : (∫ y, y ∂P) i = x i := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Plane) i
  have h1 : (∫ y, L y ∂P) = L (∫ y, y ∂P) := L.integral_comp_comm hi
  have h2 : (∫ y, L y ∂P) = ∫ _ : ι → Plane, x i ∂P := integral_congr_ae h
  rw [integral_const,probReal_univ,one_smul,h1] at h2
  exact h2

end LJ.Exp.Labels
