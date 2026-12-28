import LJExp.Vibration.Lattice
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Finite Fourier comparison on the actual `ZMod M × ZMod M` torus

Use both real components of each Fourier coefficient. Orthogonality holds for every
period, including periods with characters of order two.
-/

open scoped ComplexConjugate

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section
variable {M : ℕ} [NeZero M]

abbrev Mode (M : ℕ) := AddChar (Tor M) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def wave (ψ : Mode M) : ℝ × ℝ := ((ψ (1, 0)).arg, (ψ (0, 1)).arg)

lemma eval_char (ψ : Mode M) (v : Site) : ψ (offset M v) = chS v (wave ψ) := by
  have e : offset M v = v.1 • ((1, 0) : Tor M) + v.2 • ((0, 1) : Tor M) := by
    ext <;> simp [offset, zsmul_eq_mul]
  have h (x : Tor M) (a : ℤ) : ψ x ^ a = ch a (ψ x).arg := by
    have he := Complex.norm_mul_exp_arg_mul_I (ψ x)
    rw [ψ.norm_apply, Complex.ofReal_one, one_mul] at he
    rw [ch, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul, he]
  rw [e, ψ.map_add_eq_mul, ψ.map_zsmul_eq_zpow, ψ.map_zsmul_eq_zpow, h, h]
  rfl

def coeff (ψ : Mode M) (u : Tor M → Plane) (a : Fin 2) : ℂ :=
  ∑ i, ψ i * (u i a : ℂ)

def realMode (ψ : Mode M) (u : Tor M → Plane) : Plane :=
  WithLp.toLp 2 fun a => (coeff ψ u a).re

def imagMode (ψ : Mode M) (u : Tor M → Plane) : Plane :=
  WithLp.toLp 2 fun a => (coeff ψ u a).im

lemma coeff_diff (ψ : Mode M) (u : Tor M → Plane) (v : Site) (a : Fin 2) :
    coeff ψ (diff u v) a = (ψ (-offset M v) - 1) * coeff ψ u a := by
  have he : ∑ i, ψ i * (u (i + offset M v) a : ℂ) = ψ (-offset M v) * coeff ψ u a := by
    rw [coeff, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (offset M v)) _ _ fun i => ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← ψ.map_add_eq_mul,
      show -offset M v + (i + offset M v) = i by abel]
  simp only [coeff, diff, PiLp.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  rw [he, sub_mul, one_mul]
  rfl

lemma parseval_coeff (u : Tor M → Plane) (a b : Fin 2) :
    ∑ ψ : Mode M, coeff ψ u a * conj (coeff ψ u b) =
      (Fintype.card (Tor M) : ℂ) * ∑ i, (u i a : ℂ) * (u i b : ℂ) := by
  have h (ψ : Mode M) : coeff ψ u a * conj (coeff ψ u b) =
      ∑ i, ∑ j, ψ (i - j) * ((u i a : ℂ) * (u j b : ℂ)) := by
    rw [coeff, coeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
    ring
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma parseval_entry (u : Tor M → Plane) (v : Site) (a b : Fin 2) :
    ∑ ψ : Mode M, freq (wave ψ) v *
      (realMode ψ u a * realMode ψ u b + imagMode ψ u a * imagMode ψ u b) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, diff u v i a * diff u v i b := by
  have step (ψ : Mode M) :
      coeff ψ (diff u v) a * conj (coeff ψ (diff u v) b) =
        (freq (wave ψ) v : ℂ) * (coeff ψ u a * conj (coeff ψ u b)) := by
    have e : Complex.normSq (ψ (-offset M v) - 1) = freq (wave ψ) v := by
      rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, ψ.norm_apply,
        ψ.map_neg_eq_conj, eval_char, Complex.normSq_one, map_one, mul_one, Complex.conj_re,
        chS_re, freq]
      ring
    rw [coeff_diff, coeff_diff, map_mul, ← e, ← Complex.mul_conj]
    ring
  have h := parseval_coeff (diff u v) a b
  simp only [step] at h
  have h' := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul,
    sub_zero, mul_neg, sub_neg_eq_add] at h'
  exact h'

lemma parseval (u : Tor M → Plane) (v : Site) (A : Mat) :
    ∑ ψ : Mode M, freq (wave ψ) v * (bf A (realMode ψ u) (realMode ψ u) +
      bf A (imagMode ψ u) (imagMode ψ u)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, bf A (diff u v i) (diff u v i) := by
  have step (ψ : Mode M) :
      freq (wave ψ) v * (bf A (realMode ψ u) (realMode ψ u) +
        bf A (imagMode ψ u) (imagMode ψ u)) =
        ∑ a, ∑ b, freq (wave ψ) v *
          (realMode ψ u a * realMode ψ u b + imagMode ψ u a * imagMode ψ u b) * A a b := by
    simp only [bf, ← Finset.sum_add_distrib, ← add_mul, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [step]
  unfold bf
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Tor M)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Tor M)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, parseval_entry, ← Finset.sum_mul, mul_assoc]

lemma bf_one (x : Plane) : bf (1 : Mat) x x = ‖x‖ ^ 2 := by
  rw [bf_eq, norm_two]; simp [pow_two]

lemma parseval_sq (u : Tor M → Plane) (v : Site) :
    ∑ ψ : Mode M, freq (wave ψ) v * (‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, ‖diff u v i‖ ^ 2 := by
  simpa only [bf_one] using parseval u v 1

/-- The dimensionless gradient form in two independent lattice directions. -/
def gradSq (u : Tor M → Plane) : ℝ :=
  (∑ i, ‖diff u (1, 0) i‖ ^ 2) + ∑ i, ‖diff u (0, 1) i‖ ^ 2

lemma gradSq_nonneg (u : Tor M → Plane) : 0 ≤ gradSq u := by unfold gradSq; positivity

lemma parseval_grad (u : Tor M → Plane) :
    ∑ ψ : Mode M, sym (wave ψ) * (‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2) =
      (Fintype.card (Tor M) : ℝ) * gradSq u := by
  have e (k : ℝ × ℝ) : sym k = freq k (1, 0) + freq k (0, 1) := by
    simp [sym, freq, dotS]; ring
  simp only [e, add_mul, Finset.sum_add_distrib, parseval_sq]
  rw [gradSq, mul_add]

/-- Weighted differences for any collection of offsets. -/
lemma weighted_le {n : ℝ} (hn : 2 < n) (s : Finset NZ) (u : Tor M → Plane) :
    (∑ v ∈ s, ∑ i, wt n v * ‖diff u v.1 i‖ ^ 2) ≤ weightSum n * gradSq u := by
  have h (ψ : Mode M) := mul_le_mul_of_nonneg_right (freq_sum hn (wave ψ) s)
    (show 0 ≤ ‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2 by positivity)
  have hh := Finset.sum_le_sum fun ψ (_ : ψ ∈ Finset.univ) => h ψ
  simp only [Finset.sum_mul, mul_assoc] at hh
  rw [← Finset.mul_sum, parseval_grad, Finset.sum_comm] at hh
  have e (v : NZ) :
      ∑ ψ : Mode M, freq (wave ψ) v.1 *
        (wt n v * (‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2)) =
        (Fintype.card (Tor M) : ℝ) * ∑ i, wt n v * ‖diff u v.1 i‖ ^ 2 := by
    simp_rw [mul_left_comm (freq _ _) (wt n v), ← Finset.mul_sum, parseval_sq]
    ring
  simp only [e, ← Finset.mul_sum, mul_left_comm (weightSum n)] at hh
  simp only [← Finset.mul_sum]
  exact le_of_mul_le_mul_left hh (by positivity : 0 < (Fintype.card (Tor M) : ℝ))

end
end LJ.Exp.Vibration
