import LJExp.Atlas.Action

/-! # Contraction of the full first variation on the periodic reference

Every offset is treated separately before summing. This avoids imposing
any dihedral symmetry condition on the chosen shortest lattice words.
Both the base and displacement variations use the starting frame.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q n ℓ A B m κ β : ℝ} {χ : ℝ → ℝ}
  {y Y : I → Plane} (s : Stars P q y) {F : Plane → Plane → ℝ} {L : Response}

def work (F : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (z : Flag I) (v : NZ)
    (a b : Plane) :=
  L v (b-a) (changeBase s ℓ z v) +
    fderiv ℝ (F (triPoint ℓ v.1)) (b-a) (twist s z v b)

variable [Fintype I] (hp : ∀ i, ¬K i → ¬P i)
  (hl : 0 < ℓ) (hA : 0 ≤ A) (hB : 0 ≤ B)
  (h : Expansion F n ℓ A L) (hf : Forces F n ℓ B)

include h hf hp hl hA hB in
lemma work_sum (v : NZ) (a b : Plane) :
    |(∑ z, work s F ℓ L z v a b)-dilation s * L v (b-a) (triPoint ℓ v.1)| ≤
      (16*A*ℓ+8*B) * budget K q y * Vibration.rad v ^ (-n) * (‖a‖^2+‖b‖^2) := by
  let f := F (triPoint ℓ v.1)
  let t := triPoint ℓ v.1
  let d := (∑ z, changeBase s ℓ z v)-dilation s • t
  let w := ∑ z, twist s z v b
  have eq : (∑ z, work s F ℓ L z v a b)-dilation s * L v (b-a) t =
      L v (b-a) d + fderiv ℝ f (b-a) w := by
    simp only [work,d,t,f,w,map_sub,map_sum,map_smul,smul_eq_mul,sum_add_distrib]; ring
  rw [eq]
  have hw := wt_pos n v
  have hr := rad_pos v
  have hd := budget_nn K q y
  have hh : ‖b-a‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by rw [norm_sub_rev]; exact norm_sq_sub_le _ _
  have ht : ‖b-a‖ * ‖b‖ ≤ 2*(‖a‖^2+‖b‖^2) := by
    linarith only [hh,sq_nonneg (‖b-a‖-‖b‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖]
  have h₁ : |L v (b-a) d| ≤ 16*A*ℓ * budget K q y * Vibration.rad v ^ (-n) *
      (‖a‖^2+‖b‖^2) := by
    refine (h.bound hl v d (b-a)).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (change_sum s hp hl v) (by positivity : 0 ≤ A*Vibration.wt n v))
        hh (sq_nonneg _) (by positivity)).trans_eq ?_)
    unfold Vibration.wt; field_simp; ring
  have h₂ : |fderiv ℝ f (b-a) w| ≤ 8*B * budget K q y * Vibration.rad v ^ (-n) *
      (‖a‖^2+‖b‖^2) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ f (b-a)).le_of_opNorm_le (hf.growth hB v _) w).trans
      ((mul_le_mul_of_nonneg_left (twist_sum s hp v b) (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 4*B*budget K q y*Vibration.rad v^(-n))).trans_eq (by ring))
    unfold Vibration.wt; field_simp
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable {M : ℕ} [NeZero M]

def periodicWork (F : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (u : Tor M → Plane) :=
  ∑ v ∈ cut M, ∑ i, ∑ z, work s F ℓ L z v (u i) (u (i+offset M v.1))

include hf hp hl hA hB in
lemma all_origins (v : NZ) (u : Tor M → Plane) (h : Expansion F n ℓ A L) :
    |(∑ i, ∑ z, work s F ℓ L z v (u i) (u (i+offset M v.1))) -
      dilation s * ∑ i, L v (diff u v.1 i) (triPoint ℓ v.1)| ≤
    (16*A*ℓ+8*B) * budget K q y * Vibration.rad v ^ (-n) * (2*massSq u) := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    work_sum s hp hl hA hB h hf v (u i) (u (i+offset M v.1))).trans_eq ?_)
  have he : ∑ i, ‖u (i+offset M v.1)‖^2 = massSq u :=
    Equiv.sum_comp (Equiv.addRight _) (fun i => ‖u i‖^2)
  rw [← mul_sum,sum_add_distrib,he,two_mul]; rfl

include hp hl hA hB in
theorem periodic_stress (hn : 2 < n) (h : Expansion (Wz m n χ κ β) n ℓ A L)
    (hf : Forces (Wz m n χ κ β) n ℓ B) (u : Tor M → Plane) :
    |periodicWork s (Wz m n χ κ β) ℓ L u + 2*dilation s*compression m n χ κ β ℓ u| ≤
      (16*A*ℓ+8*B) * budget K q y * weightSum n * massSq u := by
  let c := (16*A*ℓ+8*B)*budget K q y
  have hc : 0 ≤ c := mul_nonneg (by positivity) (budget_nn _ _ _)
  have he : 2*dilation s*compression m n χ κ β ℓ u =
      -(dilation s * ∑ v ∈ cut M, ∑ i, L v (diff u v.1 i) (triPoint ℓ v.1)) := by
    rw [compression_sum hl h]; ring
  rw [periodicWork,he,← sub_eq_add_neg,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
    all_origins s hp hl hA hB hf v u h).trans ?_)
  rw [← sum_mul,← mul_sum]
  have hh := (summable_rad hn).sum_le_tsum (cut M)
    (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
  have hu := massSq_nonneg u
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc) (by positivity)).trans ?_
  have ht : 0 ≤ ∑' v : NZ, Vibration.rad v^(-n) :=
    tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _
  change c * _ * _ ≤ c * _ * _
  rw [weightSum]
  linarith only [mul_nonneg (mul_nonneg hc ht) hu]

include hl in
theorem dilation_area (s : Stars P q (Gen.resc ℓ Y)) (hp : ∀ i, ¬K i → ¬P i)
    {D : ℝ} (hD : 0 ≤ D) (hy : Labels.Square 1 D Y) :
    dilation s / 6 ≤ ((Real.sqrt 3/2*ℓ^2)⁻¹*D^2 - Labels.lCount K)/2 +
      (Labels.strain q (Gen.resc ℓ Y)+2*Labels.kCount K) := by
  have hg : Faces.FansOn ℓ q Y (Faces.free K) (Labels.nb s.f) :=
    fun i hi => s.fits i (.inl (hp _ (mem_filter.mp hi).2))
  have h₁ := Faces.radial_upper hl s.small hg hD hy (s := 1) zero_le_one
  rw [Faces.free_card,Faces.fixed_card,one_mul,one_mul,one_mul] at h₁
  have e : Faces.radial aLJ (Gen.resc ℓ Y) (Faces.free K) (Labels.nb s.f) =
      Faces.radial ℓ Y (Faces.free K) (Labels.nb s.f) := by
    have := aLJ_pos
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [Labels.resc_norm hl]; field_simp
  have h₂ := dilation_upper s K
  rw [e] at h₂
  linarith only [h₁,h₂,Labels.strain_nonneg q (Gen.resc ℓ Y),
    Nat.cast_nonneg (α := ℝ) (Labels.kCount K)]

end LJ.Exp.Atlas
