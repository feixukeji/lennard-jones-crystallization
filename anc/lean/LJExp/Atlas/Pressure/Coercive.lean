import LJExp.Atlas.Pressure.Cutoff

/-! # Localization of the coercive form and the mass term -/

open Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {A L M N : ℕ} [NeZero M] {n m ℓ κ β ε c B : ℝ} {χ : ℝ → ℝ}

lemma short_lower (hM : 16*(3*L) ≤ M) (hN : 1 ≤ N) (hL : A+1+2*N ≤ L)
    (hn : 2 < n) (hB : 0 < B) (hc : 0 < c)
    (hg : ∀ u : Tor M → Plane, c * gradSq u ≤ partForm m n ℓ ε N u)
    (hw : ∀ v, ∀ X Y x y : Plane, X-Y = x-y → ∀ r s : ℝ,
        let W := work m n χ κ β ℓ v
        let d := r^2 • x-s^2 • y
        let w := r • x-s • y
        Q m n ℓ v w - ε * (Vibration.wt n v * ‖w‖^2) -
          B*Vibration.wt n v*(r-s)^2*(‖x‖^2+‖y‖^2) ≤ W X d - W Y d)
    (X Y : Site → Plane) (z : Plane) :
    let Z := fun a => X a-Y a-z
    c * G (Gap.box A) (X-Y) ≤
      localWork m n χ κ β ℓ N L X (push A N Z) - localWork m n χ κ β ℓ N L Y (push A N Z) +
      (2*B*weightSum n)/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) Z := by
  intro Z
  have h := (mul_le_mul_of_nonneg_left (embed_G hM (by omega) (damp A N Z)
    (mono_box (by omega : A ≤ 2*L))) hc.le).trans (hg _)
  rw [common_form _ _ _ _ hM (by omega) (damp_support (by omega) Z),
    show G (Gap.box A) (damp A N Z) = _ from damp_G hN (X-Y) z A] at h
  refine h.trans (le_trans ?_ (add_le_add le_rfl (edge_sum hB hN hn A L Z)))
  simp only [localWork,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun v _ => ?_
  apply sub_le_iff_le_add.mp
  exact hw v _ _ (Z (a.1+v.1)) (Z a.1) (by unfold Z; abel) _ _

def weights (L A N : ℕ) (i : Square (3*L)) := cap A N i.1 ^ 2
def origin (L A N : ℕ) (b : ℝ) (W : Site → Plane) :=
  b • weighted (weights L A N) (restrict (3*L) W)
def shift (L A N : ℕ) (b : ℝ) (W : Site → Plane) (i : Site) := W i - origin L A N b W

lemma weights_ge (hN : 1 ≤ N) (h : A ≤ L) :
    (2*(A:ℝ)+1)^2 ≤ ∑ i, weights L A N i := by
  have hh : ((Gap.box A).card:ℝ) = ∑ a ∈ Gap.box A, cap A N a^2 := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) fun a ha => by
      rw [cap_one N hN (mono_box (Nat.le_succ A) ha),one_pow]]
    simp
  have he := hh.trans_le (sum_le_sum_of_subset_of_nonneg
    (mono_box (by omega : A ≤ 3*L)) fun i _ _ => sq_nonneg _)
  rw [box_card] at he; push_cast at he
  exact he.trans_eq (sum_attach _ (fun a => cap A N a^2)).symm

lemma shift_orth (W : Site → Plane) {b : ℝ}
    (hb : b = 0 ∨ b * (∑ i, weights L A N i) = 1) :
    let Z := shift L A N b W
    (∑ i : Square (3*L), ⟪push A N Z i.1,W i.1⟫) = sq (Gap.box (3*L)) (damp A N Z) := by
  intro Z
  let z := origin L A N b W
  have he : ⟪∑ i : Square (3*L), push A N Z i.1,z⟫ = 0 := by
    rcases hb with h|h
    · simp [z,origin,h]
    have hu : ∑ i : Square (3*L), push A N Z i.1 = 0 := by
      change ∑ i, weights L A N i • (W i.1-z) = 0
      simp only [smul_sub,sum_sub_distrib,← sum_smul,z,origin,smul_smul,
        mul_comm _ b,← mul_sum,h,one_smul,weighted,restrict,sub_self]
    rw [hu,inner_zero_left]
  have e (i : Site) : ⟪push A N Z i,W i⟫ =
      ‖damp A N Z i‖^2 + ⟪push A N Z i,z⟫ := by
    have hi : W i = Z i + z := (sub_add_cancel _ _).symm
    rw [hi,inner_add_right,push,real_inner_smul_left,real_inner_self_eq_norm_sq,damp,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp only [e,sum_add_distrib,← sum_inner,he,add_zero,sq_box]

lemma push_le (A N L : ℕ) (Z : Site → Plane) :
    sq (Gap.box (2*L)) (push A N Z) ≤ sq (Gap.box (3*L)) (damp A N Z) := by
  refine le_trans ?_ (sq_mono (mono_box (by omega : 2*L ≤ 3*L)) _)
  refine sum_le_sum fun i _ => ?_
  simp only [push,damp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (sq_nonneg _) (cap_sq A N i)
    (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

lemma damp_le (hM : A+1+N ≤ L) (Z : Site → Plane) :
    sq (Gap.box (3*L)) (damp A N Z) ≤ sq (Gap.box (A+1+2*N)) Z := by
  have he : sq (Gap.box (3*L)) (damp A N Z) = sq (Gap.box (A+1+2*N)) (damp A N Z) := by
    symm
    refine sum_subset (mono_box (by omega)) fun i _ hi => ?_
    have h : cap A N i = 0 := by_contra fun h =>
      hi (mono_box (by omega : A+1+N ≤ A+1+2*N) (cap_mem h))
    simp [damp,h]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [damp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (cap_sq A N i)

lemma inner_le_damp (hN : 1 ≤ N) (hL : A ≤ L) (Z : Site → Plane) :
    sq (Gap.box A) Z ≤ sq (Gap.box (3*L)) (damp A N Z) := by
  refine le_trans ?_ (sq_mono (mono_box (by omega : A ≤ 3*L)) _)
  exact sum_le_sum fun i hi => by
    rw [damp,cap_one N hN (mono_box (Nat.le_succ A) hi),one_smul]

lemma shift_bound (hN : 1 ≤ N) (hL : A+1+2*N ≤ L) (hA : L ≤ 4*A)
    (W : Site → Plane) (u : Plane) :
    let b := (∑ i, weights L A N i)⁻¹
    sq (Gap.box (A+1+2*N)) (shift L A N b W) ≤
      40 * sq (Gap.box (A+1+2*N)) (fun i => W i-u) := by
  intro b
  let p := weights L A N
  let z := origin L A N b W
  let S := Gap.box (A+1+2*N)
  have hp : (2*(A:ℝ)+1)^2 ≤ ∑ i, p i := weights_ge hN (by omega)
  have hp' : 0 < ∑ i, p i := lt_of_lt_of_le (by positivity) hp
  have hz : (∑ i, p i) • z = ∑ i, p i • W i.1 := smul_inv_smul₀ hp'.ne' _
  have he : (∑ i, p i) * ‖z-u‖^2 ≤ ∑ i, p i * ‖W i.1-u‖^2 := by
    have h : ∑ i, p i * ‖W i.1-z‖^2 = (∑ i, p i * ‖W i.1-u‖^2) -
        (∑ i, p i) * ‖z-u‖^2 := by
      simp only [norm_sub_sq_real,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
        ← sum_mul,← real_inner_smul_left,← sum_inner,smul_comm _ (2:ℝ),← smul_sum,← hz]
      simp only [real_inner_smul_left,real_inner_self_eq_norm_sq]
      ring
    apply sub_nonneg.mp
    rw [← h]; exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₀ : ∑ i, p i * ‖W i.1-u‖^2 ≤ sq S (fun i => W i-u) := by
    rw [show (∑ i, p i * ‖W i.1-u‖^2) = ∑ i ∈ Gap.box (3*L), cap A N i^2*‖W i-u‖^2 from
      sum_attach _ (fun i => cap A N i^2*‖W i-u‖^2)]
    rw [← sum_subset (mono_box (show A+1+2*N ≤ 3*L by omega))
      (f := fun i => cap A N i^2*‖W i-u‖^2) (fun i _ hi => by
        have e : cap A N i = 0 := by_contra fun h =>
          hi (mono_box (by omega : A+1+N ≤ A+1+2*N) (cap_mem h))
        simp [e])]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (cap_sq A N i)
  have hs : (S.card:ℝ) ≤ 16 * (∑ i, p i) := by
    have h : (2*((A+1+2*N:ℕ):ℝ)+1) ≤ 4*(2*(A:ℝ)+1) := by exact_mod_cast (by omega)
    unfold S
    rw [box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hp,pow_le_pow_left₀ (by positivity) h 2]
  have hz' := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖z-u‖)
  have h (i : Site) : ‖shift L A N b W i‖^2 ≤ 2*(‖W i-u‖^2+‖z-u‖^2) := by
    simpa only [sub_sub_sub_cancel_right] using! norm_sq_sub_le (W i-u) (z-u)
  refine (sum_le_sum (s := S) fun i _ => h i).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  change 2*(sq S (fun i => W i-u) + S.card * ‖z-u‖^2) ≤ 40*sq S (fun i => W i-u)
  linarith only [he.trans h₀,hz',sq_nn S (fun i => W i-u)]

end LJ.Exp.Atlas.Pressure
