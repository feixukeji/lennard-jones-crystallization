import LJExp.Deformation.Intrinsic.Harmonic

/-! # Two-sided bounds for the intrinsic energy and its second differences

Only the common finite cutoff enters the local compatibility argument.
All additional offsets are treated by absolute summation, independently
of the choice of bonds at each flag.
-/

open Filter Set Finset
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Stars Flag)
variable {m n tp : ℝ} {χ : ℝ → ℝ}

theorem approximation {a ε : ℝ} (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ {I : Type} [Fintype I] {y : I → Plane} {P : I → Prop} {q : ℝ}
        (s : Stars P q y) (bonds : Flag I → Finset NZ) (u v : I → Plane),
      let J := energy m n χ κ β ℓ s bonds
      let H := harmonic m n ℓ s bonds v
      |12*J v - H/2| ≤ ε * gradient s v ∧
      |12*(J (u+v) + J (u-v) - 2*J u) - H| ≤ ε * gradient s v := by
  have hw := weightSum_nonneg n
  let e := ε/(weightSum n+1)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨k,hk,h₂⟩ := bond_second hn hm hχ ha he'
  obtain ⟨C,hC,h₁⟩ := bond_error hn hm hχ ha
  refine ⟨min k (min (1/8) (e/C)),by positivity,?_⟩
  intro κ β ℓ hκ hκ' hb hl I inst y P q s bonds u v J H
  obtain ⟨hk',hκ'⟩ := le_min_iff.mp hκ'
  obtain ⟨hk₀,hk₁⟩ := le_min_iff.mp hκ'
  rw [le_div_iff₀ hC,mul_comm κ] at hk₁
  have hi : e * weightSum n ≤ ε := by
    unfold e
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hW : e * weighted n s bonds v ≤ ε * gradient s v := by
    refine (mul_le_mul_of_nonneg_left (weighted_le hn s bonds v) he'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (gradient_nn _ _)
  let W := fun (w : I → Plane) z (b : NZ) =>
    Wz m n χ κ β (triPoint ℓ b.1) (step s w z b.1)
  let F := fun z (b : NZ) => Q m n ℓ b (step s v z b.1)
  have h₃ : |∑ z, ∑ b ∈ bonds z, (W v z b - F z b / 2)| ≤ ε * gradient s v := by
    refine (masked_bound n s bonds v ?_).trans hW
    exact fun z b => (h₁ hκ hk₀ hb hl b _).trans (mul_le_mul_of_nonneg_right
      hk₁ (mul_nonneg (wt_pos n b).le (sq_nonneg _)))
  have h₄ : |∑ z, ∑ b ∈ bonds z,
      (W (u+v) z b + W (u-v) z b - 2 * W u z b - F z b)| ≤ ε * gradient s v := by
    refine (masked_bound n s bonds v ?_).trans hW
    intro z b
    simp only [W,step_add,step_sub]
    exact h₂ hκ hk' hb hl b _ _
  have hj (w) : 12 * J w = ∑ z, ∑ b ∈ bonds z, W w z b := by
    unfold J energy W; ring
  have hf : H = ∑ z, ∑ b ∈ bonds z, F z b := rfl
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum] at h₃ h₄
  rw [hj,hf,mul_sub,mul_add,mul_left_comm (12:ℝ) 2,hj,hj,hj]
  exact ⟨h₃,h₄⟩

theorem intrinsic_gap (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ c C : ℝ, 0 < κ₀ ∧ 0 < c ∧ 0 < C ∧
      ∃ R q₀ : ℝ, 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/50 ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Set.Icc 1 tp →
      ∀ {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop} {q : ℝ}, 0 < q → q ≤ q₀ →
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y R) q y) (bonds : Flag I → Finset NZ), (∀ z, cut N ⊆ bonds z) →
        ∀ u v, Labels.Locked K u → Labels.Locked K v →
        let J := energy m n χ κ β (ell m n t) s bonds
        c * gradient s v ≤ J v ∧ J v ≤ C * gradient s v ∧
        c * gradient s v ≤ J (u+v) + J (u-v) - 2*J u ∧
        J (u+v) + J (u-v) - 2*J u ≤ C * gradient s v := by
  obtain ⟨c,R,q₀,hc,hR,hq₀,hq₀',N,hN,h⟩ := harmonic_lower hn hm tp
  have ha := ell_pos hn hm (one_pos.trans htp)
  have hA := mul_nonneg (sizeQ_nonneg hn hm (ell m n tp)) (weightSum_nonneg n)
  obtain ⟨k,hk,he⟩ := approximation hn hm hχ ha (show 0 < c/4 by positivity)
  refine ⟨k,c/48,sizeQ m n (ell m n tp)*weightSum n + c,hk,by positivity,by positivity,
    R,q₀,hR,hq₀,hq₀',N,hN,?_⟩
  intro κ β t hκ hκ' hb ht I inst y K q hq hq' hs s bonds hinc u v _ hv J
  have hl := ell_lower hn hm (one_pos.trans_le ht.1) ht.2
  have h₁ := h t ht le_rfl hq hq' hs s bonds hinc v hv
  have h₂ := harmonic_upper hn hm ha hl s bonds v
  obtain ⟨e₁,e₂⟩ := he hκ hκ' hb hl s bonds u v
  obtain ⟨e₃,e₄⟩ := abs_le.mp e₁
  obtain ⟨e₅,e₆⟩ := abs_le.mp e₂
  have hg := gradient_nn s v
  dsimp only [J]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,e₃,e₄,e₅,e₆,
    mul_nonneg hc.le hg,mul_nonneg hA hg]

end LJ.Exp.Deformation.Intrinsic
