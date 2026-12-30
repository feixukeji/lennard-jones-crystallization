import LJExp.Atlas.Pressure.Remainder

/-! # Short-range part of the interior energy inequality -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {A L M N : ℕ} [NeZero M] {n m ℓ κ β ε c B : ℝ} {χ : ℝ → ℝ}

def radius (a : Site) := max a.1.natAbs a.2.natAbs
def cap (A N : ℕ) (a : Site) : ℝ :=
  min (max (((A:ℝ)+1+N-radius a)/N) 0) 1

lemma radius_le {a : Site} : radius a ≤ A ↔ a ∈ Gap.box A := by
  rw [Gap.mem_box,radius]; omega

lemma cap_one (N : ℕ) (hn : 1 ≤ N) {a : Site} (ha : a ∈ Gap.box (A+1)) :
    cap A N a = 1 := by
  refine min_eq_right (le_max_of_le_left ((le_div_iff₀ (by positivity)).mpr ?_))
  have h : (radius a:ℝ) ≤ A+1 := by exact_mod_cast radius_le.mpr ha
  linarith

lemma cap_mem {a : Site} (h : cap A N a ≠ 0) : a ∈ Gap.box (A+1+N) := by
  by_contra hh
  have h₁ : (A:ℝ)+1+N < radius a := by exact_mod_cast lt_of_not_ge (mt radius_le.mp hh)
  unfold cap at h
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
    min_eq_left zero_le_one] at h
  exact h rfl

lemma cap_sq (A N : ℕ) (a : Site) : (cap A N a)^2 ≤ 1 := by
  have h : 0 ≤ cap A N a := le_min (le_max_right ..) zero_le_one
  simpa using pow_le_pow_left₀ h (min_le_right _ _) 2

lemma cap_lip (A : ℕ) (hn : 1 ≤ N) (a : Site) (v : NZ) :
    (cap A N (a+v.1)-cap A N a)^2 ≤ 4 / (N:ℝ)^2 * Vibration.rad v ^ 2 := by
  have h₁ : |(radius a:ℝ)-radius (a+v.1)| ≤ Local.hd v.1 := by
    have h (u w d : ℕ) (h₁ : u ≤ w+d) (h₂ : w ≤ u+d) : |(u:ℝ)-w| ≤ d := by
      have h₃ : (u:ℝ) ≤ w+d := by exact_mod_cast h₁
      have h₄ : (w:ℝ) ≤ u+d := by exact_mod_cast h₂
      rw [abs_le]; constructor <;> linarith
    apply h <;> simp only [radius,Local.hd,Prod.fst_add,Prod.snd_add] <;> omega
  have h₂ : |cap A N (a+v.1)-cap A N a| ≤ 2 * Vibration.rad v / N := by
    unfold cap
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      ((abs_max_sub_max_le_abs _ _ _).trans ?_) ?_)
    swap
    · rw [sub_self,abs_zero]; have := rad_pos v; positivity
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),sub_sub_sub_cancel_left]
    exact div_le_div_of_nonneg_right (h₁.trans (hd_bound v.1)) (by positivity)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h₂ 2).trans_eq (by ring)

lemma cap_edge {v : NZ} (hv : v ∈ cut N) {a : Site}
    (hd : cap A N (a+v.1) ≠ cap A N a) :
    a+v.1 ∈ Gap.box (A+1+2*N) ∧ a ∈ Gap.box (A+1+2*N) := by
  have h := Gap.box_cut hv
  have h' : a+v.1 ∈ Gap.box (A+1+N) ∨ a ∈ Gap.box (A+1+N) := by
    by_cases ha : cap A N a = 0
    · exact Or.inl (cap_mem (ha ▸ hd))
    exact Or.inr (cap_mem ha)
  simp only [Gap.mem_box,Prod.fst_add,Prod.snd_add] at *
  omega

def edgeCost (B n : ℝ) (A N : ℕ) (Z : Site → Plane) (a : Site) (v : NZ) :=
  B*Vibration.wt n v*(cap A N (a+v.1)-cap A N a)^2*(‖Z (a+v.1)‖^2+‖Z a‖^2)

lemma edge_sum (hB : 0 < B) (hN : 1 ≤ N) (hn : 2 < n) (A L : ℕ) (Z : Site → Plane) :
    ∑ a : Square (2*L), ∑ v ∈ cut N, edgeCost B n A N Z a.1 v ≤
      (2*B*weightSum n)/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) Z := by
  let S := Gap.box (A+1+2*N)
  let f := fun a : Site => if a ∈ S then ‖Z a‖^2 else 0
  have h₀ (i : Site) : 0 ≤ f i := by unfold f; split <;> positivity
  have h (v : NZ) (hv : v ∈ cut N) (a : Site) :
      edgeCost B n A N Z a v ≤
      4*B/(N:ℝ)^2*Vibration.rad v ^ (-n) * (f (a+v.1)+f a) := by
    have hr := rad_pos v
    by_cases he : cap A N (a+v.1) = cap A N a
    · simp only [edgeCost,he,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero,zero_mul]
      exact mul_nonneg (by positivity) (add_nonneg (h₀ _) (h₀ _))
    obtain ⟨hi,hj⟩ := cap_edge hv he
    have hw := wt_pos n v
    simp only [edgeCost,f,show a+v.1 ∈ S from hi,show a ∈ S from hj,ite_true]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (cap_lip A hN a v) (mul_pos hB hw).le).trans_eq ?_) (by positivity)
    unfold Vibration.wt
    field_simp
  have hsum (v : Site) : ∑ a : Square (2*L), f (a.1+v) ≤ sq S Z := by
    let t := (Gap.box (2*L)).image (·+v)
    have he : ∑ a : Square (2*L), f (a.1+v) = ∑ a ∈ t, f a := by
      rw [show t = _ from rfl,sum_image (add_left_injective v).injOn]
      exact sum_attach _ (fun a => f (a+v))
    rw [he]
    unfold f
    rw [← sum_filter]
    exact sq_mono (fun i hi => (mem_filter.mp hi).2) Z
  have ht := (summable_rad hn).sum_le_tsum (cut N) fun v _ => Real.rpow_nonneg (rad_pos v).le _
  rw [sum_comm]
  have hz : ∑ a : Square (2*L), f a.1 ≤ sq S Z := by simpa using hsum 0
  refine le_trans (b := ∑ v ∈ cut N, 4*B/(N:ℝ)^2*Vibration.rad v ^ (-n) *
    (sq S Z + sq S Z)) (sum_le_sum fun v hv => (sum_le_sum fun a _ => h v hv a.1).trans ?_) ?_
  · rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hsum v.1) hz)
      (by have := rad_pos v; positivity)
  rw [← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
    (add_nonneg (sq_nn S Z) (sq_nn S Z))).trans_eq ?_
  unfold weightSum S
  ring

def damp (A N : ℕ) (Z : Site → Plane) (a : Site) := cap A N a • Z a
def push (A N : ℕ) (Z : Site → Plane) (a : Site) := cap A N a ^ 2 • Z a

lemma damp_support (h : A+1+N ≤ L) (Z : Site → Plane) : supported L (damp A N Z) :=
  fun _ ha => mono_box h (cap_mem fun he => ha (by rw [damp,he,zero_smul]))

lemma push_support (h : A+1+N ≤ L) (Z : Site → Plane) : supported L (push A N Z) :=
  fun _ ha => mono_box h (cap_mem fun he => ha (by simp [push,he]))

lemma damp_G (hN : 1 ≤ N) (W : Site → Plane) (z : Plane) (A : ℕ) :
    G (Gap.box A) (damp A N (fun i => W i-z)) = G (Gap.box A) W := by
  refine sum_congr rfl fun a ha => ?_
  have hi : a+(1,0) ∈ Gap.box (A+1) := add_box ha (Gap.box_unit le_rfl 0)
  have hj : a+(0,1) ∈ Gap.box (A+1) := add_box ha (Gap.box_unit le_rfl 1)
  simp only [gRow,damp,cap_one N hN hi,cap_one N hN hj,
    cap_one N hN (mono_box (Nat.le_succ A) ha),one_smul,sub_sub_sub_cancel_right]

end LJ.Exp.Atlas.Pressure
