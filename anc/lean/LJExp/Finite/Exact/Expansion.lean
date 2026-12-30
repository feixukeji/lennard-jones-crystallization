import LJExp.Finite.Exact.Deleted
import LJExp.Finite.Exact.HardCore

/-!
# Static bound on the expanded side

The area here is the area of the six sectors at the free sites after
deletion. It is the same quantity as in the vibrational comparison.
Its difference from the full triangular area is already paid for by
the pins. The interval can be reduced after the dictionary is chosen.
-/

open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Exp.Comparison (keptArea strainCost)

variable {m n t β L : ℝ} {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {z : c.Space}

def excess (c : Fiber N) (d : Box) (p : Geometry) :=
  scaledExcess d.m d.n (Gen.resc d.ℓ (c.Y d p))

lemma scaled_eq (hn : 2 < n) (hm : n < m) {ℓ : ℝ} (hl : 0 < ℓ) (Y : Fin N → Plane) :
    scaledExcess m n (Gen.resc ℓ Y) = Gen.excess m n ((Gen.spacing m n/ℓ) • Y) := by
  rw [scaledExcess,Fintype.card_fin,← Comparison.resc_twice (Gen.spacing_pos hn hm) hl Y,
    ← show ell m n 1 = Gen.spacing m n by simp [ell],← power_energy hn hm one_pos,
    Low.HF_energy hn hm,Gen.excess]

lemma excess_charges (hn : 2 < n) (hm : n < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {N : ℕ} {Y : Fin N → Plane},
      Function.Injective Y →
      let y := Gen.resc ℓ Y
      let E := scaledExcess m n y
      (∀ q : ℝ, q ≤ 1/50 → Labels.strain q y ≤ A*E) ∧
      ∀ b : ℝ, 0 < b → b ≤ 1/50 → b^2*Labels.failures b y ≤ A*E := by
  obtain ⟨K,hK,h⟩ := Local.card_nonhex_gen (Gen.pair hn hm)
  obtain ⟨D,hD,hs⟩ := Comparison.strain_free hn hm
  have ha := Gen.spacing_pos hn hm
  refine ⟨max K D,by positivity,?_⟩
  intro ℓ hl N Y hi y E
  let x := (Gen.spacing m n/ℓ) • Y
  have hx : Function.Injective x := (smul_right_injective Plane (div_pos ha hl).ne').comp hi
  have he : E = Gen.excess m n x := scaled_eq hn hm hl _
  have hy : Gen.resc (Gen.spacing m n) x = y := Comparison.resc_twice ha hl Y
  have hE : 0 ≤ E := scaled_nonneg hn hm (Gen.resc_injective hl hi)
  constructor
  · intro q hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K D) hE)
    rw [← hy,he]; exact hs hx q hq
  intro b hb hb'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left K D) hE)
  have h₁ := h b hb hb' _ _ (Gen.resc_injective ha hx)
  rw [Gen.sq_resc ha,← Gen.excess_eq hn hm hx,hy,← he] at h₁
  rw [Labels.failures,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)).trans_eq (by field_simp)

lemma cost_expanded (hn : 2 < n) (hm : n < m) (p : Geometry) :
    ∃ H : ℝ, 0 < H ∧ ∀ {β t L : ℝ}, 0 < t → ∀ {N : ℕ} {c : Fiber N},
      let d := canonical m n β t L
      c.Facts d p → strainCost c d p + c.k ≤ H * excess c d p := by
  obtain ⟨A,hA,h⟩ := excess_charges hn hm
  have ht := p.positive
  have hD : 0 < Labels.borderConst p.r := by unfold Labels.borderConst; positivity
  refine ⟨2*Labels.borderConst p.r*(A/p.τ^2)+A,by positivity,?_⟩
  intro β t L ht' N c d f
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero f.positive
  obtain ⟨h₁,h₂⟩ := h (ell_pos hn hm ht') f.injective
  have h₃ : (Labels.failures p.τ (Gen.resc d.ℓ (c.Y d p)):ℝ) ≤ A/p.τ^2 * excess c d p := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]; exact h₂ _ ht p.ok.tau
  have h₄ := (f.atMean hz).charge.trans (mul_le_mul_of_nonneg_left h₃ hD.le)
  rw [k_eq] at h₄
  have h₅ : Labels.strain p.q (Gen.resc d.ℓ (c.Y d p)) ≤ A * excess c d p := h₁ _ p.ok.test
  unfold strainCost Fiber.k
  linarith only [h₄,h₅]

theorem mean_power (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β t L : ℝ}, 0 < t → ∀ {p : Geometry}, p.q ≤ 1/10000 → 12 ≤ p.r →
      ∀ {N : ℕ} {c : Fiber N} {z : c.Space},
      let d := canonical m n β t L
      c.Facts d p → z ∈ c.sites d p →
      defectPower m (Gen.resc d.ℓ (c.Y d p)) (keptArea c d p z) ≤
        C*(excess c d p + strainCost c d p) := by
  obtain ⟨A,hA,h₁⟩ := separated_power (hn.trans hm)
  obtain ⟨B,hB,h₂⟩ := deleted_bound hn hm
  refine ⟨2*A+B,by positivity,?_⟩
  intro β t L ht p hq hr N c z d f hz
  let X := Gen.resc d.ℓ (c.X z)
  let Y := c.Y d p
  let y := Gen.resc d.ℓ Y
  let P := Local.Hexagonal p.τ₀ X
  let K := fun i : Subtype P => fixed c.s i.val
  have hl : 0 < d.ℓ := ell_pos hn hm ht
  have hi : Function.Injective y := Gen.resc_injective hl f.injective
  have hk : fixed c.s = Labels.border p.τ p.r X := Labels.Labelled.border_eq hz.2
  have hsep : separated_kept P y := by
    rintro i ⟨ν,hν⟩ j hne
    have h := Labels.sep hν p.ok.middle hne
    have h' : (1-p.δ)*‖X j-X i‖ ≤ ‖y j-y i‖ := (f.atMean hz).forward.lower i j
    rw [norm_sub_rev]
    linarith [aLJ_pos,mul_le_mul_of_nonneg_right p.ok.upper (norm_nonneg (X j-X i))]
  have hs : ∀ i j : Subtype P, i ≠ j → aLJ/2 ≤ ‖kept P y i-kept P y j‖ :=
    fun i j hij => hsep _ i.2 _ (fun e => hij (Subtype.ext e.symm))
  have hc : Deformation.clean K (kept P y) p.q 4 := by
    intro i hi j hj
    exact (f.atMean hz).trim_clean p.ok hk j ⟨i.1,hi,hj.trans
      (mul_le_mul_of_nonneg_right (by linarith) aLJ_pos.le)⟩
  have h₃ : defectPower m (kept P y) (keptArea c d p z) ≤
      A*(Labels.kCount K + Labels.strain p.q (kept P y)) :=
    h₁ (Y := kept P Y) (K := K) hl hq hs hc
  have h₄ := h₂ P hi hsep
  have h₅ : (lost P:ℝ) ≤ c.k := by
    have hh := failures_le hz
    have he : (lost P:ℝ) = failures d.ℓ p.τ₀ (c.X z) := by
      rw [failures,hexCount,Nat.card_eq_fintype_card]; rfl
    rw [he]
    exact (hex_antitone _ _ p.ok.small).trans hh
  have h₆ : (Labels.kCount K:ℝ) ≤ c.k := by
    have hle := Fintype.card_le_of_injective (fun i : Subtype K => (⟨i.val.val,i.2⟩ : c.s))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun i : c.s => i.val) e)))
    rw [Fintype.card_coe] at hle
    rw [Labels.kCount,Fintype.card_subtype]
    rw [Fintype.card_subtype] at hle
    exact Nat.cast_le.mpr hle
  have h₇ : Labels.strain p.q (kept P y) ≤ Labels.strain p.q y + 39*p.q^2*lost P := by
    have h := Labels.trim_strain p.ok (f.atMean hz).forward
    rw [Labels.failures,Nat.card_eq_fintype_card] at h
    exact h
  have h₈ : 39*p.q^2 ≤ 1 := by
    have hq₀ : 0 ≤ p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
    linarith only [pow_le_pow_left₀ hq₀ hq 2]
  have h₉ : Labels.kCount K + Labels.strain p.q (kept P y) ≤ 2*strainCost c d p := by
    change _ ≤ 2*((c.k:ℝ)+Labels.strain p.q y)
    linarith only [h₆,h₇,mul_le_mul h₈ h₅ (Nat.cast_nonneg _) zero_le_one,Labels.strain_nonneg p.q y]
  have h₁₀ : (Fintype.card (Subtype P):ℝ) ≤ Fintype.card (Fin N) :=
    Nat.cast_le.mpr (Fintype.card_subtype_le P)
  have h₁₁ : (lost P:ℝ) ≤ strainCost c d p := h₅.trans (le_add_of_nonneg_right (Labels.strain_nonneg _ _))
  have hm' : 0 < m := by linarith
  have h₁₂ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (excess c d p)) h₁₁) hB.le
  change normalizedPower m y ≤ normalizedPower m (kept P y) + B*(excess c d p+lost P) at h₄
  change defectPower m y _ ≤ _
  unfold defectPower at h₃ ⊢
  have hE : 0 ≤ excess c d p := scaled_nonneg hn hm hi
  linarith only [h₃,h₄,h₁₂,mul_le_mul_of_nonneg_left h₉ hA.le,h₁₀,
    mul_le_mul_of_nonneg_left h₁₀ hm'.le,mul_nonneg hA.le hE]

end LJ.Exp.Finite.Exact
