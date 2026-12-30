import LJExp.Finite.Exact.Seam

/-! # The hexagon test on the lift and the averaged free weight -/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open Local (perShift)
open Pinned (ee ee_mono)

variable {m n u a s τ β θ μ : ℝ} {N : ℕ} {b₁ b₂ g h : Site}

lemma seam_test (ha : 0 < Gen.spacing m n) (hd : Low.dt g h ≠ 0)
    (he : periods g h = periods b₁ b₂) (hu : 0 < u)
    (hl : ∀ x y, ‖coords (Gen.spacing m n) g h x - coords (Gen.spacing m n) g h y‖ ≤
      4*‖x-y‖/u) {x : Fin N → Plane} (hx : Function.Injective (lift m n b₁ b₂ x))
    (s τ : ℝ) :
    let a := Gen.spacing m n
    let y := wrap a g h s ∘ x
    torusHex m n τ b₁ b₂ x ≤ failures a τ y + ∑ i, hit (4*a/u) 1 (coords a g h (x i)) s := by
  intro a y
  let w := winding a g h s
  let P := fun i => perShift g h (w (x i))
  let Y := lift m n b₁ b₂ x
  have hP (i) : P i ∈ periods b₁ b₂ := by rw [← he]; exact mem_periods.mpr ⟨_,rfl⟩
  have he' (i j) : ∃ z : Site, Y (j,z) = y j + triPoint a (P i) := by
    obtain ⟨z,hz⟩ := mem_periods.mp ((periods b₁ b₂).sub_mem (hP i) (hP j))
    refine ⟨z,?_⟩
    change x j + triPoint a (perShift b₁ b₂ z) = x j - triPoint a (P j) + triPoint a (P i)
    rw [hz,Low.triPoint_sub']; abel
  have hy : Function.Injective y := by
    intro i j e
    obtain ⟨v,hv⟩ := he' i i
    obtain ⟨z,hz⟩ := he' i j
    exact congrArg Prod.fst (hx (show Y (i,v) = Y (j,z) by rw [hv,hz,e]))
  have h (i) (hn : grid 1 s (coords a g h (x i)-strip (4*a/u)) =
        grid 1 s (coords a g h (x i)+strip (4*a/u)))
      (hi : Local.Hexagonal τ (Gen.resc a y) i) :
      Local.Hexagonal τ (Gen.resc a Y) (i,0) := by
    have h₁ := (Low.hexS_of_hexagonal ha hy hi).translate (triPoint a (P i))
    have h₂ : y i + triPoint a (P i) = Y (i,0) := by
      change x i - triPoint a (P i) + _ = x i + triPoint a (perShift b₁ b₂ 0)
      rw [Local.perShift_zero,Low.triPoint_zero',add_zero,sub_add_cancel]
    rw [h₂] at h₁
    refine labelled_hex ha hx (Low.HexS.of_subset ?_ ?_ h₁)
    · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      obtain ⟨z,hz⟩ := he' i j
      exact ⟨(j,z),hz⟩
    · rintro _ ⟨⟨j,z⟩,rfl⟩ hh
      have h₃ : Y (i,0) = x i := by simp [Y,lift,Local.perShift_zero,Low.triPoint_zero']
      change ‖Y (j,z) - Y (i,0)‖ ≤ 13/10*a at hh
      rw [h₃] at hh
      have ha' : 0 < a := ha
      have h₄ : w (Y (j,z)) = w (x i) := by
        refine test_uncut (by positivity : 0 < 4*a/u) one_pos _ _ ((hl _ _).trans ?_) hn
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right hu]
        linarith
      have hm : perShift b₁ b₂ z ∈ periods g h := by rw [he]; exact mem_periods.mpr ⟨_,rfl⟩
      have h₅ : wrap a g h s (Y (j,z)) = y j := wrap_add ha hd s (x j) _ hm
      refine ⟨y j,mem_range_self j,?_⟩
      rw [← h₅]
      change Y (j,z) - triPoint a (perShift g h (w (Y (j,z)))) + triPoint a (P i) = _
      rw [h₄,sub_add_cancel]
  unfold torusHex failures hexCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype,
    ← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change (if ¬Local.Hexagonal τ (Gen.resc a Y) (i,0) then (1:ℝ) else 0) ≤
    (if ¬Local.Hexagonal τ (Gen.resc a y) i then (1:ℝ) else 0) + _
  unfold hit splitCost
  split_ifs <;> norm_num
  grind

def wrappedWeight (m n β τ θ μ u : ℝ) (g h : Site) (x : Fin N → Plane) (s : ℝ) :=
  let a := Gen.spacing m n
  let y := wrap a g h s ∘ x
  ee (μ*N + (-β*Gen.energy m n y + θ*β*failures a τ y) -
    β*(gridLoss m n u y + θ*N*(16*a/u)))

lemma wrapped_lower (hn : 2 < n) (hm : n < m) (hd : Low.dt g h ≠ 0)
    (he : periods g h = periods b₁ b₂) (hd' : Low.dt b₁ b₂ ≠ 0)
    (hu : 1 ≤ u) (hb : 0 < β) (ht : 0 ≤ θ)
    (hl : ∀ x y, ‖coords (Gen.spacing m n) g h x - coords (Gen.spacing m n) g h y‖ ≤
      4*‖x-y‖/u) {x : Fin N → Plane} (hx : Function.Injective (lift m n b₁ b₂ x))
    (hp : Summable (fun p => penaltyTerm m n u (bond m n b₁ b₂ x p))) (τ μ : ℝ) :
    let P := ∑' p, penaltyTerm m n u (bond m n b₁ b₂ x p)
    let a := Gen.spacing m n
    ee (μ*N + (-β*perE m n b₁ b₂ x + θ*β*torusHex m n τ b₁ b₂ x) -
      β*(3*P+80*θ*a*N/u)) ≤
      ∫⁻ s in Ico (0:ℝ) 1, wrappedWeight m n β τ θ μ u g h x s := by
  intro P a
  have hu' := zero_lt_one.trans_le hu
  have ha : 0 < a := Gen.spacing_pos hn hm
  let T := coords a g h
  let H := fun s => ∑ i, hit (4*a/u) 1 (T (x i)) s
  let S := fun s => ∑' p, seam m n b₁ b₂ g h x p s
  let F := fun s => (S s/2 + θ*H s) + (P+θ*N*(16*a/u))
  have hi (i) : IntegrableOn (hit (4*a/u) 1 (T (x i))) (Ico 0 1) := integrable_split _ _ _
  have hH : IntegrableOn H (Ico 0 1) := integrable_finsetSum _ fun i _ => hi i
  have h₁ : (∫ s in Ico (0:ℝ) 1, H s) ≤ N*(16*(4*a/u)) := by
    unfold H
    rw [integral_finsetSum _ fun i _ => hi i]
    refine (Finset.sum_le_sum fun i _ => hit_mean (by positivity : 0 < 4*a/u) one_pos
      (T (x i))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_one]
  obtain ⟨hS,h₂⟩ := seam_mean hn hm hd' x hl hp
  have hc : IntegrableOn (fun _ : ℝ => P+θ*N*(16*a/u)) (Ico 0 1) :=
    integrableOn_const measure_Ico_lt_top.ne
  have hF : IntegrableOn F (Ico 0 1) := ((hS.div_const 2).fun_add (hH.const_mul θ)).fun_add hc
  have h₃ : (∫ s in Ico (0:ℝ) 1, F s) ≤ 3*P + 80*θ*a*N/u := by
    unfold F
    rw [integral_add ((hS.div_const 2).fun_add (hH.const_mul θ)) hc,
      integral_add (hS.div_const _) (hH.const_mul _),integral_div,integral_const_mul,
      setIntegral_const,Real.volume_real_Ico_of_le zero_le_one,sub_zero,one_smul]
    change (∫ s in Ico (0:ℝ) 1, S s) ≤ 4*P at h₂
    have he : θ*(N*(16*(4*a/u)))+θ*N*(16*a/u) = 80*θ*a*N/u := by ring
    linarith only [he,h₂,mul_le_mul_of_nonneg_left h₁ ht]
  refine (average_exp hF h₃ _ hb).trans (lintegral_mono fun s => ee_mono ?_)
  have h₄ := seam_energy hn hm hd he hd' hu x hp s
  have h₅ := seam_test ha hd he hu' hl hx s τ
  unfold F H S P T a
  dsimp only at h₄ h₅ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₄ hb.le,
    mul_le_mul_of_nonneg_left h₅ (mul_nonneg ht hb.le)]

end LJ.Exp.Finite.Exact
