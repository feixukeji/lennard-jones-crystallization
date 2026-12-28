import LJExp.Comparison.Packing
import LJExp.Reference.Transfer

/-!
# Static bound at every size, including defects adjacent to the boundary

At the second compression the relative length factor is at least
`2^(-1/(m-n))`. A collar of its reciprocal width therefore suffices
for the one-unit packing estimate, independently of the compression.
-/

open Set
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low LJ.LowStatement Rescale

variable {m n L t R ε : ℝ} {N : ℕ} {x : Fin N → Plane}

def collar (m n : ℝ) := (Rescale.ratio m n 2)⁻¹

lemma collar_pos (m n : ℝ) : 0 < collar m n := inv_pos.mpr (ratio_pos _ _ (by norm_num))

lemma relative (hm : n < m) {s : ℝ} (hs : 1 < s) :
    Rescale.ratio m n 2 * Rescale.ratio m n s ≤ Rescale.ratio m n (2 * s - 1) := by
  rw [Rescale.ratio, Rescale.ratio, Rescale.ratio, ← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (neg_nonpos.mpr (div_nonneg zero_le_one (sub_nonneg.mpr hm.le)))

theorem finite_excess (hn : 2 < n) (hm : n < m) (ht : 1 < t) (hL : 0 ≤ L)
    (hi : Function.Injective x) (hx : ∀ i, x i ∈ squareBox L) :
    t * Gen.excess m n ((Gen.spacing m n / ell m n t) • x) ≤
      2 * (Gen.energy m n x - muT m n t * N + pT m n t * (L + collar m n) ^ 2) := by
  let s := coord m n t
  let u := 2 * s - 1
  let q := Gen.spacing m n / ell m n t
  let r := Rescale.ratio m n u * q
  have hs : 1 < s := coord_gt hn hm ht
  have hu : 1 < u := by unfold u; linarith
  have ht₀ := zero_lt_one.trans ht
  have hst : stretch m n s = t := stretch_coord hn hm ht₀
  have hsu := stretch_gt hn hm hu
  have hsu₀ := zero_lt_one.trans hsu
  have ha := Gen.spacing_pos hn hm
  have hq : 0 < q := div_pos ha (ell_pos hn hm ht₀)
  have hq' : Rescale.ratio m n s * q = 1 := by
    rw [ratio_eq hn (zero_lt_one.trans hs), hst]
    unfold q ell; field_simp
  have hr : 0 < r := mul_pos (ratio_pos _ _ (zero_lt_one.trans hu)) hq
  have hr' : 1 ≤ r * collar m n := by
    rw [collar, ← div_eq_mul_inv, one_le_div (ratio_pos _ _ (by norm_num))]
    have h := mul_le_mul_of_nonneg_right (relative hm hs) hq.le
    rwa [mul_assoc, hq', mul_one] at h
  have hscaled (i : Fin N) : (r • x) i ∈ squareBox (r * L) :=
    fun j => ⟨mul_nonneg hr.le (hx i j).1, mul_le_mul_of_nonneg_left (hx i j).2 hr.le⟩
  have hlow := square_static hn hm hsu (mul_nonneg hr.le hL)
    ((smul_right_injective Plane hr.ne').comp hi) hscaled
  have hpress := mul_nonneg (rT_pos hn hm hsu₀).le (gT_nonneg hn hm hsu.le)
  have hB : 0 ≤ grand m n u (q * (L + collar m n)) (q • x) := by
    rw [grand, smul_smul, ← mul_assoc (Rescale.ratio m n u)]
    refine div_nonneg (hlow.trans (add_le_add_right ?_ _)) hsu₀.le
    apply mul_le_mul_of_nonneg_left _ hpress
    apply pow_le_pow_left₀ (by positivity)
    change r * L + 1 ≤ r * (L + collar m n)
    rw [mul_add]
    exact add_le_add_right hr' _
  have hA : grand m n s (q * (L + collar m n)) (q • x) =
      (Gen.energy m n x - muT m n t * N + pT m n t * (L + collar m n) ^ 2) / t := by
    rw [grand, hst, smul_smul, ← mul_assoc (Rescale.ratio m n s), hq', one_smul, one_mul]
  have he := Rescale.midpoint hn hm hs (q * (L + collar m n)) (q • x)
  rw [hA, ← mul_div_assoc] at he
  have hb := (le_add_of_nonneg_right (a := Gen.excess m n (q • x)) hB).trans_eq he.symm
  rw [le_div_iff₀ ht₀, mul_comm _ t] at hb
  exact hb

lemma cf_count (ha : 0 < Gen.spacing m n) {ℓ : ℝ} (hl : 0 < ℓ) (hR : 0 < R)
    (hi : Function.Injective x) :
    (defectCount m n ℓ R ε (Local.square 0 L) (cf x)).toReal ≤
      Gen.nDefective (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
        ((Gen.spacing m n / ℓ) • x) := by
  obtain ⟨Z, hZ, h⟩ := Static.count_on_set (ε := ε) ha hl hR (cf x)
    (measurableSet_square 0 L) (Subset.refl _)
  let e : Fin N ≃ (cf x).1 := Equiv.ofInjective x hi
  have bad (z : Z) : ¬ Gen.Regular (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
      ((Gen.spacing m n / ℓ) • x) (e.symm ⟨z.1, (h _ z.2).2.choose⟩) := by
    obtain ⟨hz, hbad⟩ := (h _ z.2).2
    have he (j : (cf x).1) : x (e.symm j) = j.1 :=
      congrArg Subtype.val (e.apply_symm_apply j)
    rintro ⟨Q, π, hf, hg⟩
    apply hbad
    refine ⟨Q, e ∘ π, ?_, ?_⟩
    · intro p hp
      specialize hf p hp
      simp only [Pi.smul_apply, he, min_assoc, min_self] at hf
      exact hf
    · intro j hj
      obtain ⟨p, hp, hπ⟩ := hg (e.symm j) (by simp only [Pi.smul_apply, he]; exact hj)
      exact ⟨p, hp, by rw [Function.comp_apply, hπ, e.apply_symm_apply]⟩
  let f := fun z : Z => (⟨e.symm ⟨z.1, (h _ z.2).2.choose⟩, bad z⟩ :
    {i : Fin N // ¬ Gen.Regular (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
      ((Gen.spacing m n / ℓ) • x) i})
  have hinj : Function.Injective f := fun z w he =>
    Subtype.ext (congrArg (fun j : (cf x).1 => j.1) (e.symm.injective (congrArg Subtype.val he)))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  rw [← hZ]
  exact Nat.cast_le.mpr hle

def cost (m n t L : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  Gen.energy m n x - muT m n t * N + pT m n t * (L + collar m n) ^ 2

theorem reward_cost (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {L t : ℝ}, 0 ≤ L → 1 < t →
      ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ squareBox L) →
        θ * (defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x)).toReal ≤
          cost m n t L x / 2 := by
  obtain ⟨K, hK, h⟩ := Gen.localOrder m n hn hm
  have ha := Gen.spacing_pos hn hm
  let d := min ε (Gen.spacing m n / 4)
  let C := K * max R (Gen.spacing m n) ^ 6 * (d ^ 2)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 / (4*C), by positivity, ?_⟩
  intro L t hL ht N x hi hx
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  have hq := div_pos ha hl
  have hi' := (smul_right_injective Plane hq.ne').comp hi
  have h₁ := (cf_count (L := L) (ε := ε) ha hl hR hi).trans
    (h R d hR hd (min_le_right _ _) _ _ hi')
  have h₂ := finite_excess hn hm ht hL hi hx
  have h₃ := nonneg_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans h₁) hC
  have h₄ := (le_mul_of_one_le_left h₃ ht.le).trans h₂
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₄ hC.le).trans_eq (by unfold cost C; ring))

end LJ.Exp.Comparison
