import LJExp.Six.Cover

/-! # Local inverse frames

Vectors in the physical plane are divided by the spacing. A frame `w` takes
each of the six bonds, up to the local length error, to a unit of the
triangular lattice. Thus the admissible frames come in six equivalent choices.
-/

open Set
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q : ℝ} {u v w : ℂ}

def Z (ℓ : ℝ) (x : Plane) := toC x / (ℓ : ℂ)

lemma Z_sub (ℓ : ℝ) (x y : Plane) : Z ℓ (x-y) = Z ℓ x - Z ℓ y := by
  unfold Z
  rw [← sub_div]
  rfl

lemma Z_norm (hl : 0 < ℓ) (x : Plane) : ‖Z ℓ x‖ = ‖x‖ / ℓ := by
  rw [Z, norm_div, norm_toC, Complex.norm_real, Real.norm_of_nonneg hl.le]

def Lat (u : ℂ) := ∃ p : ℤ × ℤ, toC (triPoint 1 p) = u

lemma Lat.zero : Lat 0 := ⟨0, by rw [Gen.tri_zero]; rfl⟩
lemma Lat.one : Lat 1 := ⟨(1,0), by apply Complex.ext <;> simp [toC, triPoint]⟩

lemma Lat.sub (hu : Lat u) (hv : Lat v) : Lat (u-v) := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨p', rfl⟩ := hv
  exact ⟨p-p', by rw [← triPoint_sub]; rfl⟩

lemma Lat.neg (hu : Lat u) : Lat (-u) := by simpa using Lat.zero.sub hu
lemma Lat.add (hu : Lat u) (hv : Lat v) : Lat (u+v) := by simpa using hu.sub hv.neg

lemma Lat.mul (hu : Lat u) (hv : Lat v) : Lat (u*v) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := hu
  obtain ⟨⟨c,d⟩, rfl⟩ := hv
  refine ⟨(a*c-b*d, a*d+b*c+b*d), ?_⟩
  apply Complex.ext <;> simp [toC, triPoint]
  · linear_combination (b:ℝ)*d/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

lemma Lat.unique (hu : Lat u) (hv : Lat v) (h : ‖u - v‖ < 1) : u = v := by
  obtain ⟨p, he⟩ := hu.sub hv
  rw [← he, norm_toC] at h
  have hp : p = 0 := by_contra fun h' => h.not_ge (Gen.one_le_norm_tri h')
  exact sub_eq_zero.mp (he.symm.trans (by rw [hp, Gen.tri_zero]; rfl))

structure Turn (u : ℂ) : Prop where
  mem : Lat u
  unit : ‖u‖ = 1
  six : u^6 = 1

lemma Turn.one : Turn 1 := ⟨Lat.one, norm_one, one_pow _⟩

lemma Turn.mul (hu : Turn u) (hv : Turn v) : Turn (u*v) :=
  ⟨hu.mem.mul hv.mem, by rw [norm_mul, hu.unit, hv.unit, one_mul],
    by rw [mul_pow, hu.six, hv.six, one_mul]⟩

lemma Turn.neg (hu : Turn u) : Turn (-u) :=
  ⟨hu.mem.neg, (norm_neg _).trans hu.unit, by rw [Even.neg_pow (by decide : Even 6), hu.six]⟩

lemma Turn.pow (hu : Turn u) (k : ℕ) : Turn (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Turn.one
  | succ k ih => rw [pow_succ]; exact ih.mul hu

lemma Turn.inv (hu : Turn u) : Turn u⁻¹ := by
  have h : u^5 * u = 1 := hu.six
  rw [← eq_inv_of_mul_eq_one_left h]
  exact hu.pow 5

def omega : ℂ := toC (triPoint 1 (0,1))

lemma toC_rot (x : Plane) : toC (rot6 x) = omega * toC x := by
  apply Complex.ext <;> simp [toC, rot6_apply0, rot6_apply1, omega, triPoint] <;> ring

lemma omega_turn : Turn omega := by
  have h3 : omega ^ 3 = -1 := by
    have h := congrArg toC (rot6_pow3 (triPoint 1 (1,0)))
    have h1 : toC (triPoint 1 (1, 0)) = 1 := by apply Complex.ext <;> simp [toC, triPoint]
    rw [toC_rot, toC_rot, toC_rot, show toC (-(triPoint 1 (1,0))) =
      -toC (triPoint 1 (1,0)) from rfl, h1] at h
    linear_combination h
  have h6 : omega ^ 6 = 1 := by rw [show 6 = 3*2 from rfl, pow_mul, h3]; norm_num
  refine ⟨⟨(0,1), rfl⟩, ?_, h6⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (6:ℕ) ≠ 0)).mp
  rw [← norm_pow, h6, norm_one, one_pow]

lemma radial {x : Plane} (hl : 0 < ℓ) (h : |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) :
    |‖Z ℓ x‖ - 1| ≤ q := by
  rw [Z_norm hl]
  rw [← div_pow, show (‖x‖ / ℓ)^2 - 1 = (‖x‖ / ℓ - 1)*(‖x‖ / ℓ + 1) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < ‖x‖ / ℓ + 1)] at h
  nlinarith [mul_nonneg (abs_nonneg (‖x‖ / ℓ - 1)) (show 0 ≤ ‖x‖ / ℓ by positivity)]

lemma sq_err {x : Plane} (hl : 0 < ℓ) (h : |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ q) :
    |‖x‖ ^ 2 - ℓ ^ 2| ≤ q * ℓ ^ 2 := by
  rwa [div_sub_one (by positivity : ℓ ^ 2 ≠ 0), abs_div, abs_of_pos
    (by positivity : 0 < ℓ ^ 2), div_le_iff₀ (by positivity)] at h

lemma cone (hl : 0 < ℓ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 50)
    {x : Plane} {ν : Fin 6 → Plane}
    (hr : ∀ k, |‖ν k - x‖ ^ 2 / ℓ ^ 2 - 1| ≤ q)
    (hs : ∀ k, |‖ν (k+1) - ν k‖ ^ 2 / ℓ ^ 2 - 1| ≤ q)
    (hc : ∀ k, 0 < cross (ν k - x) (ν (k+1) - x)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ k, ∃ r, Turn r ∧ ‖w * Z ℓ (ν k - x) - r‖ ≤ 10 * q := by
  let d := fun k => Z ℓ (ν k - x)
  let w := (‖d 0‖ : ℂ) / d 0
  have h := radial hl (hr 0)
  change |‖d 0‖ - 1| ≤ q at h
  have h0 : 0 < ‖d 0‖ := by linarith [(abs_le.mp h).1]
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_self h0.ne']
  have step (k) : ‖d (k+1) - omega * d k‖ ≤ 6 / 5 * q := by
    have h1 := hex_step hl hq hq' (sq_err hl (hr k)) (sq_err hl (hr (k+1)))
      (by rw [sub_sub_sub_cancel_right]; exact sq_err hl (hs k)) (hc k)
    have e (v : Plane) : Z ℓ (rot6 v) = omega * Z ℓ v := by simp only [Z, toC_rot, mul_div_assoc]
    dsimp only [d]
    rw [← e, ← Z_sub, Z_norm hl, div_le_iff₀ hl]; exact h1
  have est (i : ℕ) : ‖w * d (Fin.ofNat 6 i) - omega ^ i‖ ≤ q + i * (6 / 5 * q) := by
    induction i with
    | zero =>
      rw [show Fin.ofNat 6 0 = 0 from rfl, Nat.cast_zero, zero_mul, add_zero, pow_zero, show w * d 0 = (‖d 0‖ : ℂ)
        from div_mul_cancel₀ _ (norm_pos_iff.mp h0), ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact h
    | succ i ih =>
      let j := Fin.ofNat 6 i
      rw [Nat.cast_succ, pow_succ, show Fin.ofNat 6 (i+1) = j+1 from Fin.ext (by
        simp [j, Fin.val_add, Fin.ofNat])]
      have e : w * d (j+1) - omega ^ i * omega =
          w * (d (j+1) - omega * d j) + omega * (w * d j - omega ^ i) := by ring
      rw [e]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, hw, omega_turn.unit, one_mul, one_mul]
      change ‖w * d j - omega ^ i‖ ≤ _ at ih
      linarith [step j]
  refine ⟨w, hw, fun k => ⟨omega ^ k.val, omega_turn.pow _, ?_⟩⟩
  have hk := est k.val
  rw [show Fin.ofNat 6 k.val = k by simp] at hk
  have h5 : (k.val : ℝ) ≤ 5 := by exact_mod_cast (show k.val ≤ 5 by omega)
  exact hk.trans (by nlinarith)

end LJ.Exp.Six
