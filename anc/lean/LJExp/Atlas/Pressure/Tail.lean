import LJExp.Atlas.Pressure.Derivative

/-! # Uniform long-force bounds, including bonds entering the chart -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration

variable {n m κ β ℓ B C σ r : ℝ} {χ : ℝ → ℝ} {M N : ℕ}

def loss (n : ℝ) (b : Finset NZ) := ∑ v ∈ b, Vibration.wt n v * scale v

lemma scale_pos (v : NZ) : 0 < scale v := one_pos.trans_le (scale_one _)

lemma loss_nn (n : ℝ) (b : Finset NZ) : 0 ≤ loss n b :=
  sum_nonneg fun v _ => (mul_pos (wt_pos n v) (scale_pos v)).le

lemma loss_tail (hn : 2 < n) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ M N : ℕ, 1 ≤ N →
      loss n (cut M \ cut N) ≤ C / ((N:ℝ)^2 * (N:ℝ)^σ) := by
  let σ := (n-2)/4
  let a := n-2*σ
  have hs : 0 < σ := by unfold σ; linarith
  have ha : 2 < a := by unfold a σ; linarith
  let b := 1 + (100001:ℝ)^σ/σ
  have hb : 0 < b := by unfold b; positivity
  have h (v : NZ) : scale v ≤ b * Vibration.rad v ^ σ := by
    have hr := rad_one v
    have hp := rad_pos v
    have h₁ := Real.log_le_rpow_div (by positivity : 0 ≤ 1 + 100000 * Vibration.rad v) hs
    have h₂ := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + 100000 * Vibration.rad v)
      (by linarith : 1 + 100000 * Vibration.rad v ≤ 100001 * Vibration.rad v) hs.le
    rw [Real.mul_rpow (by norm_num) hp.le] at h₂
    unfold b scale
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add (Real.one_le_rpow hr hs.le) (h₁.trans (div_le_div_of_nonneg_right h₂ hs.le))
  let A := 16 * (4:ℝ)^σ * b
  have hA : 0 < A := by unfold A; positivity
  have ha' : 0 ≤ ∑' v : NZ, Vibration.rad v ^ (-a) :=
    tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _
  refine ⟨σ,A*(∑' v : NZ, Vibration.rad v ^ (-a))+1,hs,by positivity,?_⟩
  intro M N hN
  rw [le_div_iff₀ (by positivity),loss,sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((summable_rad ha).sum_le_tsum (cut M \ cut N) fun v _ =>
      Real.rpow_nonneg (rad_pos v).le _) hA.le)
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv' := (mem_sdiff.mp hv).2
  rw [mem_cut,not_le] at hv'
  have hr := rad_pos v
  have hv'' : (N:ℝ) ≤ 4 * Vibration.rad v := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h v) (wt_pos n v).le)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hv'' 2)
      (Real.rpow_le_rpow (by positivity) hv'' hs.le) (by positivity) (by positivity))
    (by positivity) (by have := wt_pos n v; positivity)).trans_eq ?_
  unfold A Vibration.wt
  rw [Real.mul_rpow (by norm_num) hr.le,
    show -a = -n+σ+σ by unfold a; ring,Real.rpow_add hr,Real.rpow_add hr]
  field_simp
  ring

variable {S U Ω : Type} [Fintype S] [Fintype U] [MeasurableSpace Ω] {μ : Measure Ω}

lemma sum_at_support (i : U → S) (hi : Function.Injective i)
    (f : S → ℝ) (D : S → Plane) (hd : ∀ j, D j ≠ 0 → j ∈ Set.range i)
    (hr : 0 < r) :
    ∑ j, f j * ‖D j‖ ≤ (∑ a, (f (i a))^2) / r + r * ∑ a, ‖D (i a)‖^2 := by
  have h : ∑ a, f (i a)*‖D (i a)‖ = ∑ j, f j * ‖D j‖ :=
    Fintype.sum_of_injective i hi _ _ (fun j hj => by
      simp [show D j = 0 from by_contra fun h => hj (hd j h)]) (fun _ => rfl)
  rw [← h,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sub_le_iff_le_add,le_div_iff₀ hr]
  nlinarith only [sq_nonneg (f (i a) - r*‖D (i a)‖),sq_nonneg (f (i a)),
    sq_nonneg (r*‖D (i a)‖)]

lemma perm_bound (i : U → S) (hi : Function.Injective i) (p : Equiv.Perm S)
    (f : S → Plane) (D : S → Plane) (hd : ∀ j, D j ≠ 0 → j ∈ Set.range i)
    (hr : 0 < r) :
    ∑ j, ‖f j‖*‖D (p j) - D j‖ ≤
      (∑ a, (‖f (i a)‖^2+‖f (p.symm (i a))‖^2)) / r + 2*r * ∑ a, ‖D (i a)‖^2 := by
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (norm_sub_le (D (p j)) (D j)) (norm_nonneg (f j))).trans ?_
  simp only [mul_add,sum_add_distrib]
  have he : ∑ j, ‖f j‖*‖D (p j)‖ = ∑ j, ‖f (p.symm j)‖*‖D j‖ :=
    Fintype.sum_equiv p _ _ (fun j => by simp)
  rw [he,add_div]
  linarith only [sum_at_support i hi (fun j => ‖f j‖) D hd hr,
    sum_at_support i hi (fun j => ‖f (p.symm j)‖) D hd hr]

theorem long_bound (i : U → S) (hi : Function.Injective i) (p : NZ → Equiv.Perm S)
    (b : Finset NZ) (X : Ω → NZ → S → Plane) (hB : 0 < B)
    (hf : ∀ v, ∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖)
    (hx : ∀ v ∈ b, ∀ j, Mean μ (fun x => ‖X x v j‖^2) (C*scale v))
    (hr : 0 < r) :
    ∃ H : Ω → ℝ, Mean μ H (2*B*C*loss n b*Fintype.card U/r) ∧
      ∀ x (D : S → Plane), (∀ j, D j ≠ 0 → j ∈ Set.range i) →
        |∑ v ∈ b, ∑ j, work m n χ κ β ℓ v (X x v j) (D (p v j)-D j)| ≤
        H x + 2*B*loss n b*r * ∑ a, ‖D (i a)‖^2 := by
  let H := fun v x => B*Vibration.wt n v / r *
    ∑ a, (‖X x v (i a)‖^2 + ‖X x v ((p v).symm (i a))‖^2)
  have h (v) (hv : v ∈ b) : Mean μ (H v)
      (2*B*C*(Vibration.wt n v*scale v)*Fintype.card U/r) := by
    have hw := wt_pos n v
    have hh := (Mean.sum univ fun a => (hx v hv (i a)).add
      (hx v hv ((p v).symm (i a)))).mul (by positivity : 0 ≤ B*Vibration.wt n v/r)
    exact hh.mono (by simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring))
  refine ⟨_,(mean_sum b h).mono (by rw [← sum_div,← sum_mul,← mul_sum]; exact le_rfl),?_⟩
  intro x D hd
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [loss,mul_sum (s := b),sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have hw := wt_pos n v
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hf v _ _).trans ?_)
  simp only [mul_assoc (B*Vibration.wt n v)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (perm_bound i hi (p v) (X x v) D hd hr)
    (mul_pos hB hw).le).trans ?_
  unfold H
  rw [mul_add,div_mul_eq_mul_div,← mul_div_assoc]
  have hn : 0 ≤ ∑ a, ‖D (i a)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hB hw).le
    (sub_nonneg.mpr (scale_one v))) hr.le) hn]

end LJ.Exp.Atlas.Pressure
