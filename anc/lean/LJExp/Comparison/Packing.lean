import LJExp.Rescale.Static

/-! # A finite-square ground energy inequality with a one-unit corridor

Repeat an arbitrary labelled configuration in a square array. Distinct
copies contribute only nonpositive terms, so the asymptotic lower bound
for the static grand potential gives an exact finite-size estimate.
-/

open Filter Set
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Low LJ.LowStatement

variable {m n t L : ℝ} {N k : ℕ} {x : Fin N → Plane}

abbrev Cells (k : ℕ) := Fin 2 → Fin k

def repeatBox (L : ℝ) (k : ℕ) (x : Fin N → Plane) (i : Cells k × Fin N) : Plane :=
  x i.2 + WithLp.toLp 2 (fun j => (L + 1) * (i.1 j : ℕ))

lemma repeat_mem (hL : 0 ≤ L) (hx : ∀ i, x i ∈ squareBox L) (i : Cells k × Fin N) :
    repeatBox L k x i ∈ squareBox (k * (L + 1)) := by
  intro j
  change x i.2 j + (L + 1) * (i.1 j : ℕ) ∈ Icc (0 : ℝ) (k * (L + 1))
  have h : ((i.1 j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (i.1 j).isLt
  obtain ⟨h₁, h₂⟩ := hx i.2 j
  exact ⟨by positivity, by linarith only [h₂,
    mul_le_mul_of_nonneg_left h (show 0 ≤ L + 1 by positivity)]⟩

lemma repeat_sep (hL : 0 ≤ L) (hx : ∀ i, x i ∈ squareBox L)
    (i j : Cells k × Fin N) (hne : i.1 ≠ j.1) :
    1 ≤ ‖repeatBox L k x i - repeatBox L k x j‖ := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  refine le_trans ?_ (PiLp.norm_apply_le (repeatBox L k x i - repeatBox L k x j) p)
  rw [Real.norm_eq_abs]
  change 1 ≤ |(x i.2 p + (L + 1) * (i.1 p : ℕ)) - (x j.2 p + (L + 1) * (j.1 p : ℕ))|
  have hl : 0 ≤ L + 1 := by positivity
  rcases lt_or_gt_of_ne hp with a | a
  · have h : ((i.1 p : ℕ) : ℝ) + 1 ≤ (j.1 p : ℕ) := by exact_mod_cast a
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith only [(hx i.2 p).2, (hx j.2 p).1, mul_le_mul_of_nonneg_left h hl]
  · have h : ((j.1 p : ℕ) : ℝ) + 1 ≤ (i.1 p : ℕ) := by exact_mod_cast a
    refine le_trans ?_ (le_abs_self _)
    linarith only [(hx j.2 p).2, (hx i.2 p).1, mul_le_mul_of_nonneg_left h hl]

lemma repeat_inj (hL : 0 ≤ L) (hi : Function.Injective x) (hx : ∀ i, x i ∈ squareBox L)
    (k : ℕ) : Function.Injective (repeatBox L k x) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have hab : a = b := by
    by_contra h
    have h' := repeat_sep hL hx (a,i) (b,j) h
    rw [he, sub_self, norm_zero] at h'
    norm_num at h'
  subst b
  exact Prod.ext rfl (hi (add_right_cancel he))

lemma repeat_energy (hn : 2 < n) (hm : n < m) (hL : 0 ≤ L)
    (hx : ∀ i, x i ∈ squareBox L) (k : ℕ) :
    HF m n (repeatBox L k x) ≤ (k : ℝ) ^ 2 * Gen.energy m n x := by
  classical
  let y := repeatBox L k x
  have h (a : Cells k) (i : Fin N) :
      (∑ j, Gen.V m n ‖y (a,i) - y j‖) ≤ ∑ j, Gen.V m n ‖x i - x j‖ := by
    rw [Fintype.sum_prod_type]
    let f := fun b : Cells k => ∑ j, Gen.V m n ‖y (a,i) - y (b,j)‖
    have h₁ : ∑ b ∈ Finset.univ.erase a, f b ≤ 0 := by
      refine Finset.sum_nonpos fun b hb => Finset.sum_nonpos fun j _ =>
        V_nonpos hn hm (repeat_sep hL hx (a,i) (b,j) (Finset.mem_erase.mp hb).1.symm)
    change ∑ b, f b ≤ _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    refine add_le_of_nonpos_of_le h₁ (le_of_eq ?_)
    simp [f, y, repeatBox]
  rw [← HF_energy hn hm x, HF, Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun i _ => h a i))) (by norm_num)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, HF]
  simp only [Cells, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

theorem square_static (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hL : 0 ≤ L)
    (hi : Function.Injective x) (hx : ∀ i, x i ∈ squareBox L) :
    0 ≤ Gen.energy m n x - muT m n t * N + pT m n t * (L + 1) ^ 2 := by
  have hl : 0 < L + 1 := by positivity
  have htend : Tendsto (fun k : ℕ => (k : ℝ) * (L+1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hl
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (htend.eventually (Rescale.square_floor hn hm ht
      (show 0 < ε / (L + 1) ^ 2 by positivity)))).exists
  let e := (Fintype.equivFin (Cells k × Fin N)).symm
  have hy := h (repeatBox L k x ∘ e) ((repeat_inj hL hi hx k).comp e.injective)
    (fun i => repeat_mem hL hx (e i))
  rw [← HF_energy hn hm, HF_comp] at hy
  simp only [Cells, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow] at hy
  have e₁ : -(ε / (L + 1) ^ 2) * ((k : ℝ) * (L + 1)) ^ 2 = -ε * k ^ 2 := by
    field_simp
  rw [e₁] at hy
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) ^ 2 by positivity)
  linarith only [hy, repeat_energy hn hm hL hx k]

end LJ.Exp.Comparison
