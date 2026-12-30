import LJExp.Deformation.Decay
import LJExp.Deformation.Observation

/-! # Deleting the long bonds near pins and adding a mass

The bond set can be asymmetric. Its only geometric restriction is
proximity to the pins at the scale of each deleted bond. The cost is
computed under the minimising field of the original, uncut energy.
-/

open Finset MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {I : Type} [Fintype I] {N : ℕ} {m n ℓ κ β a A D G s : ℝ}
  {χ : ℝ → ℝ} {T : (I → Plane) →L[ℝ] (Fin N → Plane)}
  {Y y : Fin N → Plane} {K : Finset (Fin N)}

def truncated (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ)
    (Y : Fin N → Plane) (remove : Fin N → Fin N → Prop) (v : Fin N → Plane) :=
  ∑ i, ∑ j ∈ Ioi i, if remove i j then 0 else Wz m n χ κ β (Y i-Y j) (v i-v j)

def fee (n A G : ℝ) (y : Fin N → Plane) (K : Finset (Fin N)) (v : Fin N → Plane) :=
  ∑ i, ∑ j ∈ Ioi i, (2*G*missing n A K y i j) * (‖v i‖^2+‖v j‖^2)

private lemma fee_bound (hG : 0 ≤ G)
    (hw : ∀ i j, i < j → ∀ x,
      |Wz m n χ κ β (Y i-Y j) x| ≤ G * Deformation.weight n (length y i j) * ‖x‖^2)
    {remove : Fin N → Fin N → Prop}
    (hr : ∀ i j, i < j → remove i j → Deformation.outside A K y i j)
    (v : Fin N → Plane) :
    truncated m n χ κ β Y remove v ≤ Comparison.vibrationEnergy m n χ κ β Y v + fee n A G y K v := by
  simp only [truncated,Comparison.vibrationEnergy,fee,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hij := mem_Ioi.mp hj
  have hp := missing_nn n A K y i j
  split
  · rename_i h
    rw [missing,ite_eq_left (hr i j hij h)] at hp ⊢
    have h₁ := (abs_le.mp (hw i j hij (v i-v j))).1
    linarith only [h₁,mul_le_mul_of_nonneg_left (norm_sq_sub_le (v i) (v j)) (mul_nonneg hG hp)]
  exact le_add_of_nonneg_right (by positivity)

lemma fee_mean {J : (I → Plane) → ℝ} {b : ℝ} (hm : Moments J b)
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (ht : ∀ i, Mean (Pinned.density J) (fun v => ‖T v i‖^2) (D * part J))
    (hcost : ∑ i, ∑ j ∈ univ.erase i, missing n A K y i j ≤ a) :
    Mean (Pinned.density J) (fun v => fee n A G y K (T v)) (4*G*D*a*part J) := by
  refine (Mean.sum univ (fun i => Mean.sum (Ioi i) (fun j =>
    ((ht i).add (ht j)).mul (show 0 ≤ 2*G*missing n A K y i j from
      mul_nonneg (by positivity) (missing_nn _ _ _ _ _ _))))).mono ?_
  have h₁ : ∑ i, ∑ j ∈ Ioi i, missing n A K y i j ≤ a := by
    refine le_trans ?_ hcost
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_erase.mpr ⟨(mem_Ioi.mp hj).ne',mem_univ _⟩)
      (fun j _ _ => missing_nn _ _ _ _ _ _)
  simp only [← sum_mul,← mul_sum]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 4*G*D by positivity)) hm.pos.le)

lemma remove_with_mass {J : (I → Plane) → ℝ} {b : ℝ}
    {B : (I → Plane) →L[ℝ] ℝ}
    (hB : minimum J B) (hc : Continuous J) (hb : 0 < b)
    (hj : ∀ x, b*(∑ i, ‖x i‖^2) ≤ J x)
    (he : ∀ x, J x = Comparison.vibrationEnergy m n χ κ β Y (T x))
    (hD : 0 ≤ D) (hm : Moments (fun v => J v+B v) D)
    (ht : ∀ i, Mean (Pinned.density (fun v => J v+B v)) (fun v => ‖T v i‖^2)
      (D * part (fun v => J v+B v)))
    (hG : 0 ≤ G)
    (hw : ∀ i j, i < j → ∀ x,
      |Wz m n χ κ β (Y i-Y j) x| ≤ G * Deformation.weight n (length y i j) * ‖x‖^2)
    (hcost : ∑ i, ∑ j ∈ univ.erase i, missing n A K y i j ≤ a)
    {remove : Fin N → Fin N → Prop}
    (hr : ∀ i j, i < j → remove i j → Deformation.outside A K y i j) (hs : 0 ≤ s)
    (L : (I → Plane) →L[ℝ] ℝ) :
    (∫⁻ x, ee (-(J x+B x))) ≤ ee (D * (4*G*a + s*Fintype.card I)) *
      ∫⁻ x, ee (-(truncated m n χ κ β Y remove (T x)+s*(∑ i, ‖x i‖^2)+L x)) := by
  have h₁ := fee_mean hm hD hG ht hcost
  have h₂ := (Mean.sum univ hm.site).mul hs
  refine hB.compare hc hb hj hm ((h₁.add h₂).mono ?_) _ ?_ L
  · rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)
  · intro x
    rw [he,← add_assoc]
    exact add_le_add (fee_bound hG hw hr (T x)) le_rfl

theorem uniform_deletion (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
    ∀ {I : Type} [Fintype I] {N : ℕ} {Y : Fin N → Plane} {K : Finset (Fin N)}
      (T : (I → Plane) →L[ℝ] (Fin N → Plane)),
    let y := Gen.resc ℓ Y
    let J := fun x => Comparison.vibrationEnergy m n χ κ β Y (T x)
    (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
    ∀ {D b : ℝ}, 0 < b → (∀ x, b*(∑ i, ‖x i‖^2) ≤ J x) → 0 ≤ D →
    ∀ B, minimum J B → Moments (fun v => J v+B v) D →
    (∀ i, Mean (Pinned.density (fun v => J v+B v)) (fun v => ‖T v i‖^2)
      (D * part (fun v => J v+B v))) →
    ∀ remove : Fin N → Fin N → Prop,
    (∀ i j, i < j → remove i j → Deformation.outside A K y i j) →
    ∀ s, 0 ≤ s → ∀ L : (I → Plane) →L[ℝ] ℝ,
    (∫⁻ x, ee (-(J x+B x))) ≤ ee (D * (C*K.card + s*Fintype.card I)) *
      ∫⁻ x, ee (-(truncated m n χ κ β Y remove (T x)+s*(∑ i, ‖x i‖^2)+L x)) := by
  obtain ⟨k,G,hk,hk',hG,hg⟩ := physical_bonds hn hm hχ ha
  obtain ⟨F,hF,hf⟩ := missing_sum hn hA
  refine ⟨k,4*G*F,hk,by positivity,?_⟩
  intro κ β ℓ hκ hκ' hβ hℓ I inst N Y K T y J hs D b hb hj hD B hB hM hT remove hrem s hs' L
  have hl := ha.trans_le hℓ
  have hw (i j) (hij : i < j) (x) := (hg hκ hκ' hβ hℓ (length_ge hs hij.ne') (Y i-Y j)
    ((norm_sub_rev _ _).trans (bond_length hl Y i j)) 0 x).1
  have hc : Continuous J := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    have hp := length_ge hs (mem_Ioi.mp hj).ne'
    have hz : Y i-Y j ≠ 0 := norm_pos_iff.mp (by
      rw [norm_sub_rev,bond_length hl]
      exact mul_pos hl (by linarith))
    exact (continuous_Wz m n hχ hκ (hκ'.trans hk') hβ hz).comp
      (show Continuous fun x => T x i - T x j by fun_prop)
  have hcost := hf K y hs
  have eq (i : Fin N) : @Finset.erase (Fin N) (fun a b => Classical.propDecidable (a=b))
      univ i = univ.erase i :=
    congrArg (fun e : DecidableEq (Fin N) => @Finset.erase (Fin N) e univ i) (Subsingleton.elim _ _)
  simp_rw [eq] at hcost
  rw [mul_assoc (4*G)]
  exact remove_with_mass hB hc hb hj (fun _ => rfl) hD hM hT hG.le hw hcost hrem hs' L

end LJ.Exp.Deformation
