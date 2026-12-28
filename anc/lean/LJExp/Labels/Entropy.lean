import LJExp.Labels.Length

/-! # Entropy of the code, allowing variable particle number

For an arbitrary probability mass function on the code with finite mean
length, the Shannon entropy in nats is finite and bounded by `log 2`
times that mean length.
-/

open Real
noncomputable section
namespace LJ.Exp.Labels

lemma point_entropy {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    -p * log p + p ≤ (1/2 : ℝ)^n + log 2 * (p*n) := by
  rcases hp.eq_or_lt with h | h
  · subst p; simp
  have a := log_le_sub_one_of_pos (by positivity : 0 < (1/2 : ℝ)^n / p)
  rw [log_div (by positivity) h.ne',log_pow,log_div one_ne_zero (by norm_num),log_one] at a
  have b := mul_le_mul_of_nonneg_right a hp
  rw [sub_mul _ 1,div_mul_cancel₀ _ h.ne'] at b
  linarith

theorem entropy_le {k : ℕ} (p : language k → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hs : HasSum p 1) (hl : Summable fun w => p w * w.val.length) :
    Summable (fun w => -p w * log (p w)) ∧
    (∑' w, -p w * log (p w)) ≤ log 2 * ∑' w, p w * w.val.length := by
  have hk : Summable (fun w : language k => (1/2 : ℝ)^w.val.length) := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using
      (word_prefix k).summable_one_div_card_pow_length
  have hb := hk.add (hl.mul_left (log 2))
  have h0 (w) : 0 ≤ -p w * log (p w) := by
    have hu : p w ≤ 1 := hs.tsum_eq ▸ hs.summable.le_tsum w (fun b _ => hp b)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp w)) (log_nonpos (hp w) hu)
  have he : Summable fun w => -p w * log (p w) :=
    Summable.of_nonneg_of_le h0 (fun w => (le_add_of_nonneg_right (hp w)).trans
      (point_entropy (hp w) w.val.length)) hb
  refine ⟨he,?_⟩
  have h := (he.add hs.summable).tsum_le_tsum (fun w => point_entropy (hp w) w.val.length) hb
  rw [he.tsum_add hs.summable,hs.tsum_eq,hk.tsum_add (hl.mul_left _),tsum_mul_left] at h
  linarith [word_kraft k]

end LJ.Exp.Labels
