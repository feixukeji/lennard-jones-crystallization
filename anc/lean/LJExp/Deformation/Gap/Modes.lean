import LJExp.Deformation.Gap.Affine

/-! # Lower bounds for affine and oscillatory compatible modes -/

open Finset Filter Topology
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu)

variable {m n ℓ : ℝ}

def elastic (m n ℓ : ℝ) (N : ℕ) (F : Site → Plane) :=
  ∑ v ∈ cut N, Q m n ℓ v (F v.1)

def moduli (m n ℓ : ℝ) (N : ℕ) (b : ℝ) :=
  (m+b)*am m n ℓ*m*Zcut N m - (n+b)*an m n ℓ*n*Zcut N n

def areaCoeff (m n ℓ : ℝ) (N : ℕ) := moduli m n ℓ N 2 * √3 / 36

lemma affine_identity (m n : ℝ) (hl : 0 < ℓ) (N : ℕ) (A B : Plane) :
    elastic m n ℓ N (affine A B) + areaCoeff m n ℓ N * wedge (affine A B) =
      moduli m n ℓ N (-2) / 24 * unitSq (affine A B) +
      moduli m n ℓ N 2 / 12 * trace A B ^ 2 := by
  simp only [elastic,Q_eq m n hl,sum_sub_distrib,← mul_sum,power_affine,wedge_affine,
    unit_affine,areaCoeff,moduli,moment]
  ring

lemma moduli_pos (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (b : ℝ) (hb : 0 < n+b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < moduli m n ℓ N b := by
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hmn := sub_pos.mpr hm
  have hZ := Gen.Zn_pos hn
  have h₁ : ℓ ^ (m-n) * Gen.Z n ≤ Gen.Z m :=
    (le_div_iff₀ hZ).mp ((Real.rpow_le_rpow hl.le ha hmn.le).trans_eq (Gen.spacing_rpow hn hm))
  have h₂ : ℓ ^ (-n-2) * Gen.Z n ≤ ℓ ^ (-m-2) * Gen.Z m := by
    rw [show -n-2 = (-m-2)+(m-n) by ring, Real.rpow_add hl,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  let U := (m+b)*am m n ℓ*m*Gen.Z m - (n+b)*an m n ℓ*n*Gen.Z n
  have hU : 0 < U := by
    have h₃ : (n+b)*(ℓ ^ (-n-2)*Gen.Z n) < (m+b)*(ℓ ^ (-m-2)*Gen.Z m) :=
      (mul_lt_mul_of_pos_right (by linarith : n+b < m+b) (by positivity)).trans_le
        (mul_le_mul_of_nonneg_left h₂ (by linarith))
    unfold U am an
    field_simp
    linarith only [mul_pos (mul_pos hm' hn') (sub_pos.mpr h₃)]
  have ht (p : ℝ) (hp : 2 < p) : Tendsto (fun N => Zcut N p) atTop (𝓝 (Gen.Z p)) :=
    (summable_rad hp).hasSum.comp tendsto_cut
  have hu : Tendsto (fun N => moduli m n ℓ N b) atTop (𝓝 U) :=
    ((ht m (hn.trans hm)).const_mul _).sub ((ht n hn).const_mul _)
  exact ⟨U/2,half_pos hU,hu.eventually (lt_mem_nhds (half_lt_self hU))⟩

theorem affine_gap (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ A B : Plane,
      c * unitSq (affine A B) ≤ elastic m n ℓ N (affine A B) +
        areaCoeff m n ℓ N * wedge (affine A B) := by
  obtain ⟨c,hc,h₁⟩ := moduli_pos hn hm hl ha (-2) (by linarith)
  obtain ⟨d,hd,h₂⟩ := moduli_pos hn hm hl ha 2 (by linarith)
  refine ⟨c/24,by positivity,?_⟩
  filter_upwards [h₁,h₂] with N hN hN' A B
  rw [affine_identity m n hl]
  have := hd.trans hN'
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hN.le (by norm_num)) (by unfold unitSq; positivity)) (by positivity)

lemma spoke (i : Fin 6) : ‖triPoint 1 (eu i)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [norm_triPoint_sq,hexNat_cast]
  fin_cases i <;> norm_num [eu]

lemma spokes_le (k : ℝ × ℝ) : ∑ i : Fin 6, freq k (eu i) ≤ 24 * sym k := by
  have h (i : Fin 6) : freq k (eu i) ≤ 4 * sym k := by
    have h₁ : eu i ≠ 0 := by fin_cases i <;> decide
    simpa only [Vibration.rad,spoke,one_pow,mul_one] using freq_le k ⟨eu i,h₁⟩
  refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem wave_gap (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (k : ℝ × ℝ) (x : Plane),
      c * ((∑ i : Fin 6, freq k (eu i)) * ‖x‖^2) ≤
        ∑ v ∈ cut N, freq k v.1 * Q m n ℓ v x := by
  obtain ⟨c,hc,h⟩ := truncated_lower hn hm hl ha
  refine ⟨c/24,by positivity,?_⟩
  filter_upwards [h] with N hN k x
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (spokes_le k)
    (sq_nonneg ‖x‖)) (show 0 ≤ c/24 by positivity)).trans
      (le_trans (by ring_nf; exact le_rfl) (hN k x))

end LJ.Exp.Deformation.Gap
