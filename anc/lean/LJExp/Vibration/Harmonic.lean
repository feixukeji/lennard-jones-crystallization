import LJExp.Vibration.Fourier

/-! # Harmonic coercivity after truncation

At a fixed spacing at most `a`, the sharp pair bounds the full dynamical matrix
below. The omitted tail is small relative to `sym`, including near zero frequency.
-/

open Filter Topology Matrix

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {m n ℓ : ℝ} {M : ℕ} [NeZero M]

def H (m n ℓ : ℝ) (v : NZ) := HV m n (triPoint ℓ v.1)
def Q (m n ℓ : ℝ) (v : NZ) (x : Plane) := bf (H m n ℓ v) x x
def form (m n ℓ : ℝ) (u : Tor M → Plane) :=
  ∑ v ∈ cut M, ∑ i, Q m n ℓ v (diff u v.1 i)

def am (m n ℓ : ℝ) := n * ℓ ^ (-m - 2) / (m - n)
def an (m n ℓ : ℝ) := m * ℓ ^ (-n - 2) / (m - n)

lemma Q_eq (m n : ℝ) (hl : 0 < ℓ) (v : NZ) (x : Plane) :
    Q m n ℓ v x = am m n ℓ * powerQ m v x - an m n ℓ * powerQ n v x := by
  rw [Q, H, bf_HV, powerQ_scale m hl, powerQ_scale n hl, am, an]
  ring

lemma combination_le (hn : 2 < n) (hm : n < m) (a b : ℝ) (v : NZ) (x : Plane) :
    |a * powerQ m v x - b * powerQ n v x| ≤
      (|a| * qConst m + |b| * qConst n) * (wt n v * ‖x‖ ^ 2) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (powerQ_le hn hm.le v x) (abs_nonneg a)).trans_eq
    (by ring)) ((mul_le_mul_of_nonneg_left (powerQ_le hn le_rfl v x) (abs_nonneg b)).trans_eq
    (by ring))

def sizeQ (m n ℓ : ℝ) := |am m n ℓ| * qConst m + |an m n ℓ| * qConst n

lemma sizeQ_nonneg (hn : 2 < n) (hm : n < m) (ℓ : ℝ) : 0 ≤ sizeQ m n ℓ := by
  have : 0 < m := by linarith
  unfold sizeQ qConst; positivity

lemma abs_Q (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (v : NZ) (x : Plane) :
    |Q m n ℓ v x| ≤ sizeQ m n ℓ * (wt n v * ‖x‖ ^ 2) := by
  rw [Q_eq m n hl]
  exact combination_le hn hm _ _ v x

/-- Summing a full symbol, with factor two from squared first differences. -/
lemma full_lower (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k x,
      Summable (fun v : NZ => freq k v.1 * Q m n ℓ v x) ∧
      2 * c * sym k * ‖x‖ ^ 2 ≤ ∑' v : NZ, freq k v.1 * Q m n ℓ v x := by
  obtain ⟨S, -⟩ := exists_good hn hm hl ha
  obtain ⟨c, hc, hs⟩ := S.dynK_lower hn hm hl
  refine ⟨c, hc, fun k x => ?_⟩
  let y : Fin 2 → ℝ := x.ofLp
  have h : HasSum (fun v : NZ => freq k v.1 * Q m n ℓ v x)
      (2 * (y ⬝ᵥ symb (dynK m n ℓ) k *ᵥ y)) := by
    have h' := (symb_lap_quad (A := fun v => HV m n (triPoint ℓ v))
      (SPair.summable_HV hn hm hl) k y).mul_left 2
    convert h' using 2 with v
    have e : Q m n ℓ v x = y ⬝ᵥ H m n ℓ v *ᵥ y := bf_dot _ y
    rw [e, freq, H]; ring
    rfl
  refine ⟨h.summable, ?_⟩
  have e : ‖x‖ ^ 2 = y ⬝ᵥ y := norm_toLp_sq y
  rw [h.tsum_eq, e]
  linarith only [hs k y]

lemma tail_small (hn : 2 < n) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, (∑' v : {v : NZ // v ∉ cut M}, rad v.1 ^ (-n)) * A ≤ c := by
  have hs := summable_rad hn
  have h : Tendsto (fun M => ((∑' v : NZ, rad v ^ (-n)) -
      ∑ v ∈ cut M, rad v ^ (-n)) * A) atTop (𝓝 0) := by
    have h₀ := (tendsto_const_nhds (x := ∑' v : NZ, rad v ^ (-n))).sub
      (hs.hasSum.comp tendsto_cut)
    simpa only [Function.comp_def, sub_self, zero_mul] using h₀.mul_const A
  filter_upwards [h.eventually (gt_mem_nhds hc)] with M hM
  rw [← sub_eq_iff_eq_add'.mpr (hs.sum_add_tsum_subtype_compl (cut M)).symm]
  exact hM.le

lemma truncated_lower (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ k x,
      c * sym k * ‖x‖ ^ 2 ≤ ∑ v ∈ cut M, freq k v.1 * Q m n ℓ v x := by
  obtain ⟨c, hc, h⟩ := full_lower hn hm hl ha
  let A := sizeQ m n ℓ
  have hA : 0 ≤ A := sizeQ_nonneg hn hm ℓ
  refine ⟨c, hc, ?_⟩
  filter_upwards [tail_small hn (4 * A) hc] with M hM k x
  obtain ⟨hs, hb⟩ := h k x
  have ht : (∑' v : {v : NZ // v ∉ cut M}, freq k v.1.1 * Q m n ℓ v.1 x) ≤
      c * sym k * ‖x‖ ^ 2 := by
    have ht' := (((summable_rad hn).subtype (fun v => v ∉ cut M)).mul_right
      (4 * A)).mul_right (sym k * ‖x‖ ^ 2)
    refine (Summable.tsum_le_tsum (fun v => ?_) (hs.subtype _) ht').trans ?_
    · dsimp only [Function.comp_apply]
      have he := (le_abs_self _).trans (abs_Q hn hm hl v.1 x)
      refine (mul_le_mul_of_nonneg_left he (freq_nonneg _ _)).trans ?_
      calc _ = (freq k v.1.1 * wt n v.1) * (A * ‖x‖ ^ 2) := by unfold A; ring
           _ ≤ (4 * rad v.1 ^ (-n) * sym k) * (A * ‖x‖ ^ 2) :=
             mul_le_mul_of_nonneg_right (freq_wt n k _) (by positivity)
           _ = _ := by ring
    · rw [tsum_mul_right, tsum_mul_right, mul_assoc c]
      exact mul_le_mul_of_nonneg_right hM (mul_nonneg (sym_nonneg _) (sq_nonneg _))
  rw [← hs.sum_add_tsum_subtype_compl (cut M)] at hb
  linarith only [hb, ht]

/-- Coercivity of the truncated harmonic form at any fixed spacing `0 < ℓ ≤ a`. -/
theorem form_lower (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (u : Tor M → Plane),
      c * gradSq u ≤ form m n ℓ u := by
  obtain ⟨c, hc, h⟩ := truncated_lower hn hm hl ha
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with M hM
  intro inst u
  have step (ψ : Mode M) :
      c * (sym (wave ψ) * (‖realMode ψ u‖ ^ 2 + ‖imagMode ψ u‖ ^ 2)) ≤
      ∑ v ∈ cut M, freq (wave ψ) v.1 *
        (Q m n ℓ v (realMode ψ u) + Q m n ℓ v (imagMode ψ u)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    exact add_le_add (hM _ _) (hM _ _)
  have h₁ := Finset.sum_le_sum fun ψ (_ : ψ ∈ Finset.univ) => step ψ
  rw [← Finset.mul_sum, parseval_grad, Finset.sum_comm] at h₁
  simp only [Q, parseval, ← Finset.mul_sum, mul_left_comm c] at h₁
  exact le_of_mul_le_mul_left h₁ (by positivity : 0 < (Fintype.card (Tor M) : ℝ))

end
end LJ.Exp.Vibration
