import LJExp.Vibration.Point

/-! # Periodic blocks and their seams

Two periods can be compared on the torus of side their product. For blocks of
side `M`, an offset `v` has at most `8 M |v|` exceptional starting sites in each
block. This estimate includes offsets outside its interaction cutoff.
-/

open Set

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {M N P : ℕ} [NeZero M] [NeZero N] [NeZero P]

def valFin (M : ℕ) [NeZero M] : ZMod M ≃ Fin M where
  toFun i := ⟨i.val, i.val_lt⟩
  invFun i := (i.val : ZMod M)
  left_inv i := ZMod.natCast_zmod_val i
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def joinAxis (h : N * M = P) : (ZMod N × ZMod M) ≃ ZMod P :=
  ((Equiv.prodCongr (valFin N) (valFin M)).trans finProdFinEquiv).trans
    ((finCongr h).trans (valFin P).symm)

lemma joinAxis_eq (h : N * M = P) (i : ZMod N) (j : ZMod M) :
    joinAxis h (i,j) = ((j.val : ℕ) : ZMod P) + M * (i.val : ZMod P) := by
  change ((j.val + M * i.val : ℕ) : ZMod P) = _
  push_cast
  rfl

def join (h : N * M = P) : (Tor N × Tor M) ≃ Tor P :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (joinAxis h) (joinAxis h))

def block (h : N * M = P) (u : Tor P → Plane) (i : Tor N) (j : Tor M) : Plane :=
  u (join h (i,j))

def inside (j : ZMod M) (t : ℤ) := 0 ≤ (j.val : ℤ) + t ∧ (j.val : ℤ) + t < M

def good (v : NZ) (j : Tor M) : Prop :=
  v ∈ cut M ∧ inside j.1 v.1.1 ∧ inside j.2 v.1.2

private lemma axis_add (h : N * M = P) (i : ZMod N) (j : ZMod M) (t : ℤ)
    (hj : inside j t) :
    joinAxis h (i, j + (t : ZMod M)) = joinAxis h (i,j) + (t : ZMod P) := by
  let q := ((j.val : ℤ) + t).toNat
  have he : (q : ℤ) = (j.val : ℤ) + t := Int.toNat_of_nonneg hj.1
  have hq : q < M := by exact_mod_cast (show (q : ℤ) < M by rw [he]; exact hj.2)
  have hc (d : ℕ) : (q : ZMod d) = (j.val : ZMod d) + (t : ZMod d) := by
    exact_mod_cast congrArg (fun a : ℤ => (a : ZMod d)) he
  have e := hc M
  rw [ZMod.natCast_zmod_val] at e
  rw [joinAxis_eq, joinAxis_eq, ← e, ZMod.val_natCast_of_lt hq, hc]
  abel

lemma join_add (h : N * M = P) (i : Tor N) {j : Tor M} {v : NZ} (hj : good v j) :
    join h (i, j + offset M v.1) = join h (i,j) + offset P v.1 :=
  Prod.ext (axis_add h _ _ _ hj.2.1) (axis_add h _ _ _ hj.2.2)

omit [NeZero M] [NeZero P] in
lemma cut_subset (h : N * M = P) : cut M ⊆ cut P := by
  have hM : M ≤ P := by rw [← h]; exact Nat.le_mul_of_pos_left M (NeZero.pos N)
  intro v hv
  rw [mem_cut] at hv ⊢
  exact hv.trans (by gcongr)

open Classical in
private lemma axis_card (M : ℕ) [NeZero M] (t : ℤ) :
    (Finset.univ.filter (fun j : ZMod M => ¬ inside j t)).card ≤ t.natAbs := by
  classical
  let f := fun j : ZMod M => if t < 0 then j.val else M - 1 - j.val
  rw [← Finset.card_range t.natAbs]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have := i.val_lt
    rw [Finset.mem_coe, Finset.mem_range]
    unfold f
    unfold inside at h
    split <;> omega
  · intro i _ j _ he
    apply ZMod.val_injective M
    have := i.val_lt
    have := j.val_lt
    unfold f at he
    split at he <;> omega

open Classical in
lemma seam_sum (M : ℕ) [NeZero M] (v : NZ) :
    (∑ j : Tor M, if good v j then (0 : ℝ) else 1) ≤ 8 * M * rad v := by
  classical
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  by_cases hv : v ∈ cut M
  · have h (j : Tor M) : (if good v j then (0 : ℝ) else 1) ≤
        (if ¬ inside j.1 v.1.1 then 1 else 0) + (if ¬ inside j.2 v.1.2 then 1 else 0) := by
      rw [good, and_iff_right hv]
      split_ifs <;> norm_num
      tauto
    have h₁ (t : ℤ) : (∑ j : ZMod M, if ¬ inside j t then (1 : ℝ) else 0) ≤ |(t : ℝ)| := by
      rw [Finset.sum_boole]
      have e : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [← e]
      exact_mod_cast axis_card M t
    have h₂ : |(v.1.1 : ℝ)| + |(v.1.2 : ℝ)| ≤ 8 * rad v := by
      have he : rad v ^ 2 = (v.1.1 : ℝ) ^ 2 + v.1.1 * v.1.2 + (v.1.2 : ℝ) ^ 2 := by
        rw [rad, norm_triPoint_sq, hexNat_cast, one_pow, one_mul]
      have := rad_pos v
      nlinarith [sq_abs (v.1.1 : ℝ), sq_abs (v.1.2 : ℝ),
        sq_nonneg (|(v.1.1 : ℝ)| - |(v.1.2 : ℝ)|), sq_nonneg ((v.1.1 : ℝ) + v.1.2)]
    refine (Finset.sum_le_sum fun j _ => h j).trans ?_
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ i : ZMod M, ∑ _j : ZMod M, if ¬ inside i v.1.1 then (1 : ℝ) else 0) +
      (∑ _i : ZMod M, ∑ j : ZMod M, if ¬ inside j v.1.2 then (1 : ℝ) else 0) ≤ _
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (h₁ v.1.1) (h₁ v.1.2) |>.trans h₂)
      hM.le]
  · simp only [good, hv, false_and, ite_false, Finset.sum_const, Finset.card_univ,
      Tor, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, mul_one]
    rw [mem_cut, not_le] at hv
    nlinarith

lemma rad_weight_sum {n : ℝ} (hn : 2 < n) (s : Finset NZ) :
    ∑ v ∈ s, rad v * wt n v ≤ weightSum n := by
  have h₁ : 0 ≤ ∑' v : NZ, rad v ^ (-n) := tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _
  refine le_trans (Finset.sum_le_sum (g := fun v => rad v ^ (-n)) fun v _ => ?_)
    (((summable_rad hn).sum_le_tsum _ fun v _ => Real.rpow_nonneg (rad_pos v).le _).trans ?_)
  · have := rad_pos v
    unfold wt
    field_simp
    exact rad_one _
  · unfold weightSum; linarith

end
end LJ.Exp.Vibration
