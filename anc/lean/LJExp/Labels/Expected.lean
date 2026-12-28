import LJExp.Labels.Order
import LJExp.Labels.Entropy

/-! # Averaging the cost over words

For a fixed set of anchors one may mix laws on classes with different
numbers of free sites. Both the expected strain of their means and the
entropy are finite without separate integrability hypotheses.
-/

open Function MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {ℓ τ t q R ε C B : ℝ}

lemma strain_le_card (q : ℝ) (x : ι → Plane) :
    strain q x ≤ Fintype.card ι * q^2 := by
  have h (i) : deviation q x i ^ 2 ≤ q^2 := by
    by_cases he : Hexagonal q x i
    · obtain ⟨ν,hν⟩ := he
      obtain ⟨h1,h2⟩ := deviation_spec hν
      exact pow_le_pow_left₀ h2.tau_nonneg h1 _
    · rw [deviation_bad he]; simpa using sq_nonneg q
  simpa only [strain,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

def classStrain (ℓ τ t q R ε C B : ℝ) (w : language k) (s : ℝ) :=
  ∃ l, ∃ x : Sites k l → Plane, ∃ P : Measure (Sites k l → Plane), IsProbabilityMeasure P ∧
    Physical (pins k l) ℓ τ t R ε w.val x ∧ Square C B x ∧
    (∀ᵐ z ∂P, Physical (pins k l) ℓ τ t R ε w.val z ∧ Same (pins k l) x z) ∧
    s = strain q (Gen.resc ℓ (∫ z, z ∂P))

lemma class_bounds (ha : 0 < ℓ) (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C)
    {w : language k} {s : ℝ} (hw : classStrain ℓ τ t q R ε C B w s) :
    0 ≤ s ∧ s ≤ (k + packing (aLJ/ℓ*C)*B^2)*q^2 ∧
    (w.val.length : ℝ) ≤ codeConst (aLJ/ℓ*C) ε * Real.log (2*B) * (k+s) := by
  obtain ⟨l,x,P,hP,hx,hb,hz,rfl⟩ := hw
  have hb' := hb.bounded hC hB
  have hm := (physical_mean ha h hB hC hx hb' hz).1
  refine ⟨strain_nonneg _ _,?_,by simpa only [pins_k] using hm.length⟩
  obtain ⟨p,_,hp⟩ := hx
  have hc := (counts_packed hp.1 h.tau hB (mul_nonneg (div_pos aLJ_pos ha).le hC)
    (hb'.resc ha)).1
  rw [pins_l] at hc
  apply (strain_le_card _ _).trans
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hc _) (sq_nonneg _)

/-- Entropy in natural units. `s w` is the strain of the mean under
the conditional law for `w`; only words of positive mass need a law. -/
theorem entropy_cost (ha : 0 < ℓ) (h : Parameters τ t q R ε) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (p s : language k → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : HasSum p 1)
    (hw : ∀ w, 0 < p w → classStrain ℓ τ t q R ε C B w (s w)) :
    Summable (fun w => p w * s w) ∧ Summable (fun w => -p w * Real.log (p w)) ∧
    (∑' w, -p w * Real.log (p w)) ≤ Real.log 2 * (codeConst (aLJ/ℓ*C) ε * Real.log (2*B) *
      (k + ∑' w, p w * s w)) := by
  let A := codeConst (aLJ/ℓ*C) ε * Real.log (2*B)
  let M := (k + packing (aLJ/ℓ*C)*B^2)*q^2
  have b (w) : 0 ≤ p w*s w ∧ p w*s w ≤ p w*M ∧
      p w*w.val.length ≤ A * (p w*k + p w*s w) := by
    rcases (hp w).eq_or_lt with e|e
    · simp [← e]
    obtain ⟨b1,b2,b3⟩ := class_bounds ha h hB hC (hw w e)
    refine ⟨mul_nonneg e.le b1,mul_le_mul_of_nonneg_left b2 e.le,?_⟩
    unfold A
    rw [← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left b3 e.le
  have h1 : Summable (fun w => p w*s w) := Summable.of_nonneg_of_le
    (fun w => (b w).1) (fun w => (b w).2.1) (hs.summable.mul_right M)
  have h2 := hs.summable.mul_right (k : ℝ)
  have h3 := (h2.add h1).mul_left A
  have hl : Summable (fun w => p w*w.val.length) := Summable.of_nonneg_of_le
    (fun w => mul_nonneg (hp w) (Nat.cast_nonneg _)) (fun w => (b w).2.2) h3
  obtain ⟨he,he'⟩ := entropy_le p hp hs hl
  refine ⟨h1,he,he'.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))⟩
  have h4 := hl.tsum_le_tsum (fun w => (b w).2.2) h3
  rw [tsum_mul_left,h2.tsum_add h1,tsum_mul_right,hs.tsum_eq,one_mul] at h4
  exact h4

end LJ.Exp.Labels
