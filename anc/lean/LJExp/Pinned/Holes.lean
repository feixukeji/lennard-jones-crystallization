import LJExp.Pinned.Uniform

/-! # Occupied and free sites

`P` is the free set, `Q` the occupied set. The complement of `Q` consists
of holes. Only the sites of `Q \ P` are counted as pins. A collar of
fixed width, independent of the temperature, protects every free site.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M R : ℕ} [NeZero M] (P Q : Tor M → Prop) [DecidablePred P]

def collar (R : ℕ) := ∀ v ∈ cut R, ∀ i, P i → Q (i + offset M v.1)

def holes : Mask M := fun v i =>
  ¬(P i ↔ P (i+offset M v.1)) ∧ ¬(Q i ∧ Q (i+offset M v.1))

omit [NeZero M] in
lemma collar_both (hp : ∀ i, P i → Q i) (hc : collar P Q R)
    (v : NZ) (hv : v ∈ cut R) (i : Tor M) (h : ¬(P i ↔ P (i+offset M v.1))) :
    Q i ∧ Q (i+offset M v.1) := by
  by_cases hi : P i
  · exact ⟨hp i hi,hc v hv i hi⟩
  have hj : P (i+offset M v.1) := by tauto
  let w : NZ := ⟨-v.1,neg_ne_zero.mpr v.2⟩
  have hw : w ∈ cut R := by
    simpa only [mem_cut,w,rad,Local.triPoint_neg,norm_neg] using hv
  have he : offset M w.1 = -offset M v.1 := by ext <;> simp [offset,w]
  have h₁ := hc w hw _ hj
  rw [he,add_neg_cancel_right] at h₁
  exact ⟨h₁,hp _ hj⟩

omit [NeZero M] in
lemma holes_distant (hp : ∀ i, P i → Q i) (hc : collar P Q R) :
    distant R (holes P Q) :=
  fun v i h hv => h.2 (collar_both P Q hp hc v hv i h.1)

omit [NeZero M] [DecidablePred P] in
lemma holes_exterior : exterior P (holes P Q) := fun _ _ h => h.1

def pin (i : Tor M) : ℝ := if Q i ∧ ¬P i then 1 else 0

lemma boundary_pins (hp : ∀ i, P i → Q i) (hc : collar P Q R) (hr : 4 ≤ R) :
    boundary P ≤ 4 * ∑ i, pin P Q i := by
  have h₁ (v : NZ) (hv : v ∈ cut R) :
      ∑ i, ‖diff (flag P) v.1 i‖^2 ≤ 2 * ∑ i, pin P Q i := by
    have e : ∑ i, pin P Q (i+offset M v.1) = ∑ i, pin P Q i :=
      Equiv.sum_comp (Equiv.addRight (offset M v.1)) (pin P Q)
    rw [two_mul]
    conv_rhs => rhs; rw [← e]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [diff,← jump_eq]
    by_cases h : P i ↔ P (i+offset M v.1)
    · rw [jump,ite_eq_left h]
      unfold pin; split_ifs <;> norm_num
    obtain ⟨h₂,h₃⟩ := collar_both P Q hp hc v hv i h
    rw [jump,ite_eq_right h]
    by_cases hi : P i
    · have hj : ¬P (i+offset M v.1) := by tauto
      simp [pin,h₂,h₃,hi,hj]
    · have hj : P (i+offset M v.1) := by tauto
      simp [pin,h₂,h₃,hi,hj]
  have hu (v : NZ) (he : v.1 = (1,0) ∨ v.1 = (0,1)) : v ∈ cut R := by
    have h : rad v ^ 2 = 1 := by
      rw [rad,norm_triPoint_sq,hexNat_cast]; rcases he with h|h <;> rw [h] <;> norm_num
    rw [mem_cut]
    have hr' : (4:ℝ) ≤ R := by exact_mod_cast hr
    nlinarith
  have hx := h₁ ⟨(1,0),by simp⟩ (hu _ (.inl rfl))
  have hy := h₁ ⟨(0,1),by simp⟩ (hu _ (.inr rfl))
  exact (add_le_add hx hy).trans_eq (by ring)

lemma W_zero (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (z : Plane) : Wz m n χ κ β z 0 = 0 := by
  simp [Wz,Lz,iteratedDeriv_const]

lemma holes_eq (hp : ∀ i, P i → Q i)
    (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (x : Field P) :
    cutEnergy m n χ κ β ℓ P (holes P Q) x =
      1/2 * ∑ i, ∑ v ∈ cut M, if Q i ∧ Q (i+offset M v.1) then
        Wz m n χ κ β (triPoint ℓ v.1) (diff (extend P x) v.1 i) else 0 := by
  rw [cutEnergy, Kper_eq, deleted, ← mul_sub]
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun v _ => ?_
  by_cases h : Q i ∧ Q (i+offset M v.1)
  · simp [holes,h]
  by_cases hj : P i ↔ P (i+offset M v.1)
  · have h₁ : ¬P i := fun hi => h ⟨hp _ hi,hp _ (hj.mp hi)⟩
    have h₂ := mt hj.mpr h₁
    simp [holes,h,diff,extend_out P x _ h₁,extend_out P x _ h₂,W_zero]
  · simp [holes,h,hj]

end LJ.Exp.Pinned
