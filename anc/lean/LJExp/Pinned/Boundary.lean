import LJExp.Pinned.Compare
import LJExp.Reference.Bound

/-! # The cost of crossing an arbitrary cut

Apply the Fourier bound to the binary field of the cut. This makes the
total cost proportional to the number of nearest-neighbour transitions,
even for sets with holes and for exponents close to two.
-/

open Finset MeasureTheory
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] (P : Tor M → Prop) [DecidablePred P]
variable {n A B : ℝ}

def flag (i : Tor M) : Plane := if P i then 0 else !₂[1,0]

def jump (i j : Tor M) : ℝ := if P i ↔ P j then 0 else 1

def boundary := gradSq (flag P)

def crossing (n : ℝ) := ∑ v ∈ cut M, ∑ i, Vibration.wt n v * jump P i (i+offset M v.1)

omit [NeZero M] in
lemma jump_nonneg (i j : Tor M) : 0 ≤ jump P i j := by unfold jump; split <;> norm_num

omit [NeZero M] in
lemma jump_eq (i j : Tor M) : jump P i j = ‖flag P j - flag P i‖ ^ 2 := by
  by_cases hi : P i <;> by_cases hj : P j <;> simp [jump,flag,hi,hj,Low.norm_two]

lemma crossing_nonneg (n : ℝ) : 0 ≤ crossing P n :=
  sum_nonneg fun v _ => sum_nonneg fun _ _ => mul_nonneg (wt_pos n v).le (jump_nonneg P _ _)

lemma crossing_le (hn : 2 < n) : crossing P n ≤ weightSum n * boundary P := by
  simp only [crossing,jump_eq]
  exact weighted_le hn _ (flag P)

lemma boundary_le : boundary P ≤ 8 * count (outside P) := by
  refine (Reference.grad_le _).trans (le_of_eq ?_)
  rw [massSq, ← Fintype.sum_subtype_add_sum_subtype P]
  have h₁ (i : Subtype P) : ‖flag P i.1‖^2 = 0 := by simp [flag,i.property]
  have h₂ (i : Subtype (outside P)) : ‖flag P i.1‖^2 = 1 := by
    have hi : ¬P i.1 := i.2
    simp [flag,hi,Low.norm_two]
  simp only [h₁,h₂,sum_const_zero,zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one,count]

def face (n A : ℝ) (x : Field P) :=
  ∑ v ∈ cut M, ∑ i, (A * Vibration.wt n v * jump P i (i+offset M v.1)) *
    (‖extend P x i‖ ^ 2 + ‖extend P x (i+offset M v.1)‖ ^ 2)

lemma mass_extend (x : Field P) : massSq (extend P x) = ∑ i, ‖x i‖ ^ 2 := by
  rw [massSq, ← Fintype.sum_subtype_add_sum_subtype P]
  have h₁ (i : Subtype P) := extend_in P x i.1 i.property
  have h₂ (i : Subtype (outside P)) := extend_out P x i.1 i.property
  simp only [h₁,h₂,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,add_zero]

lemma face_mean {J : Field P → ℝ} (h : Moments J B) (hB : 0 ≤ B) (hA : 0 ≤ A) (n : ℝ) :
    Mean (density J) (face P n A) (2 * A * crossing P n * B * part J) := by
  have hm (i : Tor M) : Mean (density J) (fun x => ‖extend P x i‖ ^ 2) (B * part J) := by
    by_cases hi : P i
    · simp only [extend_in P _ _ hi]; exact h.site _
    simp only [extend_out P _ _ hi, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact mul_nonneg hB h.pos.le⟩
  refine (Mean.sum (cut M) fun v => Mean.sum univ fun i =>
    ((hm i).add (hm (i+offset M v.1))).mul (mul_nonneg (mul_nonneg hA (wt_pos n v).le)
      (jump_nonneg P i (i+offset M v.1)))).mono (le_of_eq ?_)
  simp only [crossing, mul_sum, sum_mul]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring

lemma total_mean {J : (Tor M → Plane) → ℝ} (h : Moments J B) :
    Mean (density J) massSq ((M:ℝ)^2 * (B * part J)) := by
  refine (Mean.sum univ h.site).mono (le_of_eq ?_)
  rw [sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow]

lemma pinned_mass_mean {J : Field P → ℝ} (h : Moments J B) :
    Mean (density J) (fun x => mass M / 2 * massSq (extend P x))
      ((mass M / 2 * count P * B) * part J) := by
  simp only [mass_extend]
  refine ((Mean.sum univ h.site).mul (half_pos (mass_pos M)).le).mono (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,count]
  ring

end LJ.Exp.Pinned
