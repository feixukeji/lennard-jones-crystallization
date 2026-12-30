import LJExp.Deformation.Missing
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Uniform estimates on bonds in arbitrary physical directions

Choose a lattice vector of integer length between `d` and `3d` for each
bond of length `d ≥ 1/2` in lattice units. An orthogonal change of frame
and a bounded rescaling then give the full lattice estimates.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration

variable {n m l ℓ d κ β : ℝ} {χ : ℝ → ℝ} {z : Plane}

private lemma realization (hl : 0 < l) (hℓ : l ≤ ℓ)
    (hd : 1/2 ≤ d) (hz : ‖z‖ = ℓ*d) :
    ∃ (v : NZ) (b : ℝ) (U : Plane ≃ₗᵢ[ℝ] Plane),
      d ≤ Vibration.rad v ∧ l/3 ≤ b ∧ U (triPoint b v.1) = z := by
  let k := ⌈d⌉₊
  have h₁ : d ≤ k := Nat.le_ceil _
  have h₂ : (k:ℝ) < d+1 := Nat.ceil_lt_add_one (by linarith)
  have hk : 0 < (k:ℝ) := by linarith
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  let v : NZ := ⟨((k:ℤ),0),fun e => hk' (congrArg Prod.fst e)⟩
  have hv : Vibration.rad v = k := by
    apply (pow_left_inj₀ (rad_pos v).le hk.le two_ne_zero).mp
    rw [Vibration.rad,norm_triPoint_sq,hexNat_cast]
    simp [v]
  let b := ℓ*d/k
  have hb : l/3 ≤ b := by
    unfold b
    rw [le_div_iff₀ hk]
    nlinarith
  have hb' : 0 < b := by linarith
  have e : ‖triPoint b v.1‖ = ‖z‖ := by
    rw [norm_scaled hb',hv,hz,show b = _ from rfl,div_mul_cancel₀ _ hk.ne']
  exact ⟨v,b,_,h₁.trans_eq hv.symm,hb,Submodule.reflection_sub e⟩

theorem physical_bonds (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hl : 0 < l) :
    ∃ k C : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < C ∧ ∀ {κ β ℓ d : ℝ}, 0 < κ → κ ≤ k → 0 < β →
    l ≤ ℓ → 1/2 ≤ d → ∀ z : Plane, ‖z‖ = ℓ*d →
    ∀ x y, |Wz m n χ κ β z y| ≤ C*weight n d*‖y‖^2 ∧
      |Wz m n χ κ β z (x+y) + Wz m n χ κ β z (x-y) - 2*Wz m n χ κ β z x| ≤
        C*weight n d*‖y‖^2 := by
  have ha : 0 < l/3 := by positivity
  obtain ⟨A,hA,h⟩ := bond_upper hn hm hχ ha
  obtain ⟨k,B,hk,hB,h'⟩ := Pinned.uniform_second hn hm hχ ha
  refine ⟨min k (1/8),A+B,by positivity,min_le_right _ _,by positivity,?_⟩
  intro κ β ℓ d hκ hκ' hb hℓ hd z hz x y
  obtain ⟨v,b,U,hv,hl',rfl⟩ := realization hl hℓ hd hz
  have hd0 : 0 < d := by linarith
  have hw : Vibration.wt n v ≤ weight n d := by
    unfold Vibration.wt weight
    exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hd0 hv (by linarith : -n ≤ 0)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd0.le hv 2))
  have hw' := wt_pos n v
  have h₁ := h hκ (hκ'.trans (min_le_right _ _)) hb hl' v (U.symm y)
  have h₂ := h' hκ (hκ'.trans (min_le_left _ _)) hb hl' v (U.symm x) (U.symm y)
  dsimp only at h₂
  have e (x) : Wz m n χ κ β (U (triPoint b v.1)) x =
      Wz m n χ κ β (triPoint b v.1) (U.symm x) := by
    simpa only [U.apply_symm_apply] using Pinned.frame m n χ κ β U (triPoint b v.1) (U.symm x)
  simp only [e,map_add,map_sub]
  rw [U.symm.norm_map] at h₁ h₂
  exact ⟨h₁.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩

variable {I : Type} {Y : I → Plane}

lemma bond_length (hl : 0 < ℓ) (Y : I → Plane) (i j : I) :
    ‖Y j - Y i‖ = ℓ * length (Gen.resc ℓ Y) i j := by
  have := aLJ_pos
  rw [length,Labels.resc_norm hl]
  field_simp

lemma length_ge (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖Y i-Y j‖) {i j} (h : j ≠ i) :
    1/2 ≤ length Y i j := (le_div_iff₀ aLJ_pos).mpr (by linarith only [hs _ _ h])

private lemma ordered_le {N : ℕ} (y v : Fin N → Plane) (A : ℝ) (hn : 0 ≤ A)
    (g : Fin N → Fin N → ℝ)
    (h : ∀ i j, i < j → |g i j| ≤ A * weight n (length y i j) * ‖v j - v i‖^2) :
    |∑ i, ∑ j ∈ Ioi i, g i j| ≤ A * physicalForm n y v := by
  have hdec : (fun a b : Fin N => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  have eq (i : Fin N) : @Finset.erase (Fin N) (fun a b => Classical.propDecidable (a=b))
      univ i = univ.erase i :=
    congrArg (fun e : DecidableEq (Fin N) => @Finset.erase (Fin N) e univ i) hdec
  simp only [physicalForm,eq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Ioi i ⊆ univ.erase i from fun j hj =>
      mem_erase.mpr ⟨(mem_Ioi.mp hj).ne',mem_univ _⟩) ?_)
  · exact sum_le_sum fun j hj => (h i j (mem_Ioi.mp hj)).trans_eq (mul_assoc ..)
  intro j _ _
  have := aLJ_pos
  unfold weight length; positivity

theorem physical_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (hl : 0 < l) :
    ∃ k C : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < C ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β →
    l ≤ ℓ → ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
      let y := Gen.resc ℓ Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → Buffered K y →
      ∀ u v, Labels.Locked K v →
      let J := Comparison.vibrationEnergy m n χ κ β Y
      |J v| ≤ C * shortSq y v ∧ |J (u+v)+J (u-v)-2*J u| ≤ C * shortSq y v := by
  obtain ⟨k,A,hk,hk',hA,h⟩ := physical_bonds hn hm hχ hl
  have := formCost_nn n
  refine ⟨k,A * formCost n + 1,hk,hk',by positivity,?_⟩
  intro κ β ℓ hκ hκ' hb hℓ N Y K y hs hg u v hv J
  let W (i j) := Wz m n χ κ β (Y i-Y j)
  let E := fun (x : Fin N → Plane) i j => W i j (x i-x j)
  have he (i j) (hij : i < j) :
      |E v i j| ≤ A * weight n (length y i j) * ‖v j-v i‖^2 ∧
      |E (u+v) i j+E (u-v) i j-2*E u i j| ≤ A * weight n (length y i j) * ‖v j-v i‖^2 := by
    have h₁ := h hκ hκ' hb hℓ (length_ge hs hij.ne') (Y i-Y j)
      ((norm_sub_rev _ _).trans (bond_length (hl.trans_le hℓ) Y i j)) (u i-u j) (v i-v j)
    simp only [E,Pi.add_apply,Pi.sub_apply,show u i+v i-(u j+v j) = u i-u j+(v i-v j) by abel,
      show u i-v i-(u j-v j) = u i-u j-(v i-v j) by abel]
    rw [norm_sub_rev (v j)]
    exact h₁
  have h₂ := (mul_le_mul_of_nonneg_left (physical_bound hn hs hg hv) hA.le).trans
    (show A * (formCost n*shortSq y v) ≤ (A*formCost n+1)*shortSq y v from
      by linarith only [shortSq_nn y v])
  have h₃ := (ordered_le y v A hA.le (fun i j => E (u+v) i j+E (u-v) i j-2*E u i j)
    (fun i j hij => (he i j hij).2)).trans h₂
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h₃
  exact ⟨(ordered_le y v A hA.le (E v) (fun i j hij => (he i j hij).1)).trans h₂,h₃⟩

end LJ.Exp.Deformation
