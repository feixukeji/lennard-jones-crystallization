import LJExp.Faces.Bound

/-!
# First variation of a single face and of a complete star

The squared distance from the rotated edge gives the exact remainder
in the identity for squared side lengths. Replacing these by lengths
costs another quadratic term. No displacement field is needed.
-/

open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Local (rot6 cross)
open Labels (Fan Flag deviation strain)

variable {ι : Type} {x : ι → Plane} {ν : Fan ι} {F : Finset ι} {ℓ q : ℝ} {i : ι}

def stretch (ℓ : ℝ) (u : Plane) : ℝ := ‖u‖ / ℓ - 1

def spoke (ℓ : ℝ) (x : ι → Plane) (ν : Fan ι) (z : Flag ι) :=
  stretch ℓ (x (ν z.1 z.2) - x z.1)

def rim (ℓ : ℝ) (x : ι → Plane) (ν : Fan ι) (z : Flag ι) :=
  stretch ℓ (x (ν z.1 (z.2+1)) - x (ν z.1 z.2))

lemma stretch_le (ha : 0 < ℓ) {v : Plane} (h : |‖v‖^2 / ℓ^2 - 1| ≤ q) :
    |stretch ℓ v| ≤ q := by
  have he : ‖v‖^2 / ℓ^2 - 1 = stretch ℓ v * (‖v‖ / ℓ + 1) := by
    unfold stretch; rw [← div_pow]; ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ / ℓ + 1)] at h
  exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (by positivity))).trans h

lemma stretch_bounds (ha : 0 < ℓ) (h : Local.HexAt q (Gen.resc ℓ x) i (ν i)) (b : Fin 6) :
    |spoke ℓ x ν (i,b)| ≤ q ∧ |rim ℓ x ν (i,b)| ≤ q :=
  ⟨stretch_le ha ((Labels.error_iff ha).mp (h.len b)),
   stretch_le ha ((Labels.error_iff ha).mp (h.side b))⟩

lemma rotation_identity (u v : Plane) :
    √3 * cross u v = (‖u‖^2 + ‖v‖^2 + ‖v-u‖^2)/2 - ‖v-rot6 u‖^2 := by
  rw [norm_sub_sq_real v (rot6 u),rot6.norm_map,Local.inner_rot6,
    norm_sub_sq_real v u, real_inner_comm u v]
  ring

/-- Exact error after the three first derivatives at the equilateral face
have been subtracted. The normalised area of that face is `1/2`. -/
theorem face_identity (ha : 0 < ℓ) (a b c : Plane)
    (hc : 0 < cross (b-a) (c-a)) :
    area a b c / (√3/2 * ℓ^2) - 1/2 -
        (stretch ℓ (b-a) + stretch ℓ (c-a) + stretch ℓ (c-b))/3 =
      (stretch ℓ (b-a)^2 + stretch ℓ (c-a)^2 + stretch ℓ (c-b)^2)/6 -
        ‖c-a-rot6 (b-a)‖^2 / (3 * ℓ^2) := by
  have h3 : 0 < √3 := by positivity
  have hr := rotation_identity (b-a) (c-a)
  rw [sub_sub_sub_cancel_right] at hr
  have hcross : area a b c / (√3/2 * ℓ^2) = √3 * cross (b-a) (c-a) / (3 * ℓ^2) := by
    rw [area,abs_of_pos hc]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hcross, hr]
  unfold stretch
  field_simp
  ring

theorem face_linear (ha : 0 < ℓ) (hq : q ≤ 1/50)
    (h : Local.HexAt q (Gen.resc ℓ x) i (ν i)) (b : Fin 6) :
    |weight x ν (i,b) / (√3/2 * ℓ^2) - 1/2 -
      (spoke ℓ x ν (i,b) + spoke ℓ x ν (i,b+1) + rim ℓ x ν (i,b))/3| ≤ q^2/2 := by
  have hc := (Labels.cross_iff ha _ _ _ _).mp (h.ccw b)
  have hs := Local.hex_step ha h.tau_nonneg hq
    (squared_error ha ((Labels.error_iff ha).mp (h.len b)))
    (squared_error ha ((Labels.error_iff ha).mp (h.len (b+1))))
    (by rw [sub_sub_sub_cancel_right]; exact squared_error ha ((Labels.error_iff ha).mp (h.side b))) hc
  have he : ‖x (ν i (b+1))-x i-rot6 (x (ν i b)-x i)‖^2 / (3*ℓ^2) ≤ q^2/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hs 2, mul_nonneg (sq_nonneg q) (sq_nonneg ℓ)]
  have hb := stretch_bounds ha h b
  have h1 := sq_le_sq.mpr (hb.1.trans (le_abs_self q))
  have h2 := sq_le_sq.mpr ((stretch_bounds ha h (b+1)).1.trans (le_abs_self q))
  have h3 := sq_le_sq.mpr (hb.2.trans (le_abs_self q))
  have eid := face_identity ha _ _ _ hc
  change |area _ _ _ / _ - _ - _| ≤ _
  rw [show area (x i) (x (ν i b)) (x (ν i (b+1))) / (√3/2 * ℓ^2) - 1/2 -
      (spoke ℓ x ν (i,b) + spoke ℓ x ν (i,b+1) + rim ℓ x ν (i,b))/3 =
      (spoke ℓ x ν (i,b)^2 + spoke ℓ x ν (i,b+1)^2 + rim ℓ x ν (i,b)^2)/6 -
      ‖x (ν i (b+1))-x i-rot6 (x (ν i b)-x i)‖^2 / (3*ℓ^2) from eid]
  rw [abs_le]
  have h4 : 0 ≤ spoke ℓ x ν (i,b)^2 + spoke ℓ x ν (i,b+1)^2 + rim ℓ x ν (i,b)^2 := by positivity
  have h5 : 0 ≤ ‖x (ν i (b+1))-x i-rot6 (x (ν i b)-x i)‖^2 / (3*ℓ^2) := by positivity
  constructor <;> linarith only [h1,h2,h3,h4,h5,he]

lemma star_linear (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : Local.HexAt q (Gen.resc ℓ x) i (ν i)) :
    |(∑ b, weight x ν (i,b)) / 3 / (√3/2 * ℓ^2) - 1 -
      (2 * (∑ b, spoke ℓ x ν (i,b)) + ∑ b, rim ℓ x ν (i,b))/9| ≤ q^2 := by
  let d := fun b : Fin 6 => weight x ν (i,b) / (√3/2 * ℓ^2) - 1/2 -
      (spoke ℓ x ν (i,b) + spoke ℓ x ν (i,b+1) + rim ℓ x ν (i,b))/3
  have hs := (Finset.abs_sum_le_sum_abs d Finset.univ).trans
    (Finset.sum_le_sum fun b _ => face_linear ha hq h b)
  have he : ∑ b, spoke ℓ x ν (i,b+1) = ∑ b, spoke ℓ x ν (i,b) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin 6)) (fun b => spoke ℓ x ν (i,b))
  unfold d at hs
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, he, Nat.cast_ofNat] at hs
  rw [abs_le] at hs ⊢
  rw [div_right_comm (∑ b, weight x ν (i,b)) 3]
  constructor <;> linarith only [hs.1,hs.2]

variable [Fintype ι]

theorem linear_with_rims (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) :
    |normalized ℓ x F ν - F.card -
      (2 * (∑ i ∈ F, ∑ b, spoke ℓ x ν (i,b)) + ∑ i ∈ F, ∑ b, rim ℓ x ν (i,b))/9| ≤
      strain q (Gen.resc ℓ x) := by
  let d := fun i => (∑ b, weight x ν (i,b)) / 3 / (√3/2 * ℓ^2) - 1 -
      (2 * (∑ b, spoke ℓ x ν (i,b)) + ∑ b, rim ℓ x ν (i,b))/9
  have he : ∀ i ∈ F, |d i| ≤ deviation q (Gen.resc ℓ x) i ^ 2 := by
    intro i hi
    obtain ⟨he',hh⟩ := Labels.deviation_spec (h i hi)
    exact star_linear ha (he'.trans hq) hh
  have h1 := ((Finset.abs_sum_le_sum_abs d F).trans (Finset.sum_le_sum he)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun _ _ _ => sq_nonneg _))
  unfold d at h1
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact h1

end LJ.Exp.Faces
