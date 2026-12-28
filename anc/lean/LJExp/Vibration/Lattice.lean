import LJExp.Vibration.Bond

/-! # Truncation and summable Fourier majorants for lattice bonds -/

open Set Filter Topology

namespace LJ.Exp.Vibration

open LJ LJ.Low

noncomputable section

def rad (v : NZ) := ‖triPoint 1 v.1‖

lemma rad_one (v : NZ) : 1 ≤ rad v := norm_triPoint_pos one_pos v.2

lemma rad_pos (v : NZ) : 0 < rad v := one_pos.trans_le (rad_one v)

lemma norm_scaled {ℓ : ℝ} (hl : 0 < ℓ) (v : NZ) :
    ‖triPoint ℓ v.1‖ = ℓ * rad v := by
  rw [Local.triPoint_smul, norm_smul, Real.norm_of_nonneg hl.le]; rfl

lemma finite_cut (M : ℕ) : {v : NZ | rad v ≤ (M : ℝ) / 4}.Finite := by
  have h := finite_sites_ball (ℓ := 1) one_pos 0 (M / 4) (by positivity)
  simp only [zero_sub, norm_neg] at h
  exact h.preimage (f := Subtype.val) Subtype.val_injective.injOn

def cut (M : ℕ) : Finset NZ := (finite_cut M).toFinset

@[simp] lemma mem_cut {M : ℕ} {v : NZ} : v ∈ cut M ↔ rad v ≤ (M : ℝ) / 4 :=
  (finite_cut M).mem_toFinset

lemma tendsto_cut : Tendsto cut atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun i j hij v hv => ?_) (fun v => ?_)
  · rw [mem_cut] at hv ⊢
    exact hv.trans (by gcongr)
  · obtain ⟨M, hM⟩ := exists_nat_gt (4 * rad v)
    exact ⟨M, mem_cut.mpr (by linarith)⟩

abbrev Tor (M : ℕ) := ZMod M × ZMod M

def offset (M : ℕ) (v : Site) : Tor M := ((v.1 : ZMod M), (v.2 : ZMod M))

def diff {M : ℕ} (u : Tor M → Plane) (v : Site) (i : Tor M) := u (i + offset M v) - u i

/-- Rewrite the subtype sum from the statement as a finite sum over offsets. -/
lemma Kper_eq (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) [NeZero M] (u : Tor M → Plane) :
    Kper m n χ κ β ℓ M u = 1 / 2 * ∑ v ∈ cut M, ∑ i,
      Wz m n χ κ β (triPoint ℓ v.1) (diff u v.1 i) := by
  let e : ↥(cut M) ≃ {v : Site // v ≠ 0 ∧ ‖triPoint 1 v‖ ≤ M / 4} :=
    (Equiv.subtypeEquivRight (fun _ => mem_cut)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun v : Site => v ≠ 0)
        (fun v => ‖triPoint 1 v‖ ≤ M / 4))
  rw [Kper, Finset.sum_comm (s := cut M)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.tsum_eq, ← Finset.tsum_subtype]
  rfl

def wt (n : ℝ) (v : NZ) := rad v ^ (-n) / rad v ^ 2

lemma wt_pos (n : ℝ) (v : NZ) : 0 < wt n v := by
  have := rad_pos v
  unfold wt; positivity

lemma summable_rad {n : ℝ} (hn : 2 < n) : Summable fun v : NZ => rad v ^ (-n) := by
  refine (summable_Zs (σ := n / 2) (by linarith)).congr fun v => ?_
  rw [rad, norm_triPoint zero_le_one, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

def freq (k : ℝ × ℝ) (v : Site) : ℝ := 2 - 2 * Real.cos (dotS v k)

lemma freq_nonneg (k : ℝ × ℝ) (v : Site) : 0 ≤ freq k v := by
  unfold freq; linarith [Real.cos_le_one (dotS v k)]

lemma freq_le (k : ℝ × ℝ) (v : NZ) : freq k v.1 ≤ 4 * rad v ^ 2 * sym k := by
  have h := norm_chS_sub_sq v.1 0 k
  have he : chS v.1 k = ch 1 (dotS v.1 k) := by rw [chS_eq]; simp [ch]
  simp only [he, chS_zero, norm_sq_ch_one, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sym_nonneg k))
  rw [rad, norm_triPoint_sq, hexNat_cast]
  nlinarith [sq_nonneg ((v.1.1 : ℝ) + v.1.2)]

lemma freq_wt (n : ℝ) (k : ℝ × ℝ) (v : NZ) :
    freq k v.1 * wt n v ≤ 4 * rad v ^ (-n) * sym k := by
  have := rad_pos v
  refine (mul_le_mul_of_nonneg_right (freq_le k v) (wt_pos n v).le).trans_eq ?_
  unfold wt
  field_simp

def weightSum (n : ℝ) := 4 * ∑' v : NZ, rad v ^ (-n)

lemma weightSum_nonneg (n : ℝ) : 0 ≤ weightSum n := by
  unfold weightSum
  exact mul_nonneg (by norm_num) (tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _)

lemma freq_sum {n : ℝ} (hn : 2 < n) (k : ℝ × ℝ) (s : Finset NZ) :
    ∑ v ∈ s, freq k v.1 * wt n v ≤ weightSum n * sym k := by
  refine (Finset.sum_le_sum fun v _ => freq_wt n k v).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, weightSum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((summable_rad hn).sum_le_tsum s fun v _ => Real.rpow_nonneg (rad_pos v).le _) (by norm_num))
    (sym_nonneg k)

/-- Pure power Hessian in unit lattice coordinates. -/
def powerQ (p : ℝ) (v : NZ) (d : Plane) :=
  bf (pH (p / 2) (triPoint 1 v.1)) d d

lemma powerQ_scale (p : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (v : NZ) (d : Plane) :
    bf (pH (p / 2) (triPoint ℓ v.1)) d d = ℓ ^ (-p - 2) * powerQ p v d := by
  have h := rad_pos v
  rw [powerQ, bf_pH, bf_pH, norm_scaled hl, Local.triPoint_smul ℓ, real_inner_smul_left,
    mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), sq_rpow ℓ hl, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_sub hl, Real.rpow_two]
  change _ = _ * ((rad v ^ 2) ^ (-(p / 2)) *
    (-2 * (p / 2) * (‖d‖ ^ 2 / rad v ^ 2) +
      4 * (p / 2) * (p / 2 + 1) * (inner ℝ (triPoint 1 v.1) d / rad v ^ 2) ^ 2))
  field_simp

def qConst (p : ℝ) := p + p * (p + 2)

lemma powerQ_le {p n : ℝ} (hn : 2 < n) (hp : n ≤ p) (v : NZ) (d : Plane) :
    |powerQ p v d| ≤ qConst p * wt n v * ‖d‖ ^ 2 := by
  have hr := rad_pos v
  have hp' : 0 < p := by linarith
  have h₁ : (inner ℝ (triPoint 1 v.1) d / rad v ^ 2) ^ 2 ≤ ‖d‖ ^ 2 / rad v ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (triPoint 1 v.1) d) 2
    rw [sq_abs, mul_pow] at h
    rw [div_pow]
    field_simp
    simpa [rad, mul_comm] using h
  rw [powerQ, bf_pH]
  change |(rad v ^ 2) ^ (-(p / 2)) * _| ≤ _
  rw [sq_rpow _ hr, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have he : qConst p * wt n v * ‖d‖ ^ 2 = rad v ^ (-n) * (qConst p * (‖d‖ ^ 2 / rad v ^ 2)) := by
    unfold wt; ring
  rw [he]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (rad_one v) (neg_le_neg hp)) ?_
    (abs_nonneg _) (by positivity)
  change |-2 * (p / 2) * (‖d‖ ^ 2 / rad v ^ 2) +
    4 * (p / 2) * (p / 2 + 1) * (inner ℝ (triPoint 1 v.1) d / rad v ^ 2) ^ 2| ≤ _
  rw [abs_le, qConst]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p * (p + 2) by positivity)
  have h₃ : 0 ≤ p * (‖d‖ ^ 2 / rad v ^ 2) := by positivity
  have h₄ : 0 ≤ p * (p + 2) * (inner ℝ (triPoint 1 v.1) d / rad v ^ 2) ^ 2 := by positivity
  constructor <;> linarith only [h₂, h₃, h₄]

end
end LJ.Exp.Vibration
