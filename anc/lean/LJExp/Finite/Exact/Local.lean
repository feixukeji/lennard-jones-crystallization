import LJExp.Finite.Exact.Reward
import LJExp.Finite.CanonicalCut

/-!
# Passing from a configuration to the product on the cut pieces

Only the attraction is charged at a cut. A diagonal displacement in
each direction detects every centre whose test can change. The external
set and its one-body energy may be retained in each local integral.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site EF HexS im cI)
open Pinned (ee ee_mono)

variable {N : ℕ} {m n ℓ β τ θ μ u s : ℝ} {Λ : Set Plane} {J : Finset Site}

def strip (ℓ : ℝ) : Plane := !₂[2*ℓ,2*ℓ]

def hit (ℓ u : ℝ) (x : Plane) (s : ℝ) :=
  splitCost u (x - strip ℓ) (x + strip ℓ) s

lemma hit_nonneg (ℓ u s : ℝ) (x : Plane) : 0 ≤ hit ℓ u x s := by
  unfold hit splitCost; split <;> norm_num

lemma hit_mean (hl : 0 < ℓ) (hu : 0 < u) (x : Plane) :
    (∫ s in Ico (0:ℝ) 1, hit ℓ u x s) ≤ 16*ℓ/u := by
  refine (split_mean hu _ _).trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ hu.le))
  have h : ‖strip ℓ‖ ≤ 2*(2*ℓ) := by
    refine Local.norm_le_of_coord fun i => ?_
    fin_cases i <;> simp [strip,abs_of_pos hl]
  rw [show x - strip ℓ - (x + strip ℓ) = -(strip ℓ + strip ℓ) by abel,norm_neg]
  linarith [norm_add_le (strip ℓ) (strip ℓ)]

lemma test_uncut (hl : 0 < ℓ) (hu : 0 < u) (x y : Plane) (hy : ‖y-x‖ ≤ 13/10*ℓ)
    (hx : grid u s (x-strip ℓ) = grid u s (x+strip ℓ)) :
    grid u s y = grid u s x := by
  have key (i : Fin 2) : ⌊y i/u+s⌋ = ⌊x i/u+s⌋ := by
    have he : ⌊(x-strip ℓ) i/u+s⌋ = ⌊(x+strip ℓ) i/u+s⌋ := by
      fin_cases i
      · exact congrArg Prod.fst hx
      · exact congrArg Prod.snd hx
    have hs : strip ℓ i = 2*ℓ := by fin_cases i <;> rfl
    rw [PiLp.sub_apply,PiLp.add_apply,hs] at he
    have h₁ := (Local.abs_coord_le (y-x) i).trans hy
    rw [PiLp.sub_apply,abs_le] at h₁
    have h (z : ℝ) (hz : x i - 2*ℓ ≤ z) (hz' : z ≤ x i + 2*ℓ) :
        ⌊z/u+s⌋ = ⌊(x i+2*ℓ)/u+s⌋ :=
      le_antisymm (Int.floor_mono (by gcongr))
        (he.symm.le.trans (Int.floor_mono (by gcongr)))
    exact (h _ (by linarith) (by linarith)).trans (h _ (by linarith) (by linarith)).symm
  exact Prod.ext (key 0) (key 1)

def bad (ℓ τ : ℝ) (Y : Set Plane) (X : Finset Plane) (x : Plane) : ℝ :=
  if HexS ℓ τ ((X : Set Plane) ∪ Y) x then 0 else 1

def score (m n β ℓ τ θ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ) (X : Finset Plane) :=
  ∑ x ∈ X, (μ - β*V x + θ*β*bad ℓ τ Y X x -
    β/2 * ∑ y ∈ X, Gen.V m n ‖x-y‖)

def localWeight (m n β ℓ τ θ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ) (X : Finset Plane) :=
  ee (score m n β ℓ τ θ μ Y V X)

lemma score_eq (m n β ℓ τ θ μ : ℝ) (Y : Set Plane) (V : Plane → ℝ) (X : Finset Plane) :
    score m n β ℓ τ θ μ Y V X =
      μ*X.card - β*(EF m n X + ∑ x ∈ X, V x) + θ*β*∑ x ∈ X, bad ℓ τ Y X x := by
  simp only [score,EF,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul]
  ring

lemma weight_le (hn : 2 < n) (hm : n < m) (hb : 0 < β) (ht : 0 ≤ θ)
    {V : Plane → ℝ} {A : ℝ} (hV : ∀ z, -A ≤ V z) (Y : Set Plane) (ℓ τ μ : ℝ) :
    ∃ B : ℝ≥0∞, 1 ≤ B ∧ B ≠ ⊤ ∧ ∀ X : Finset Plane,
      localWeight m n β ℓ τ θ μ Y V X ≤ B ^ X.card := by
  let c := max 0 (μ - β*(Gen.e m n - A) + θ*β)
  refine ⟨ee c,?_,ENNReal.ofReal_ne_top,fun X => ?_⟩
  · simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using
      ee_mono (show 0 ≤ c from le_max_left _ _)
  have h₁ := Finset.sum_le_sum (s := X) fun x _ => hV x
  have h₂ := Finset.sum_le_sum (s := X) fun x _ =>
    (show bad ℓ τ Y X x ≤ 1 by unfold bad; split <;> norm_num)
  rw [Finset.sum_const,nsmul_eq_mul] at h₁ h₂
  rw [localWeight,score_eq,ee,ee,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h₃ : μ - β*(Gen.e m n-A)+θ*β ≤ c := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) X.card),
    mul_le_mul_of_nonneg_left (add_le_add (Low.EF_ge hn hm X) h₁) hb.le,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht hb.le)]

def tile (Λ : Set Plane) (u s : ℝ) (j : Site) := {x | x ∈ Λ ∧ grid u s x = j}

lemma tile_measurable (hΛ : MeasurableSet Λ) (u s : ℝ) (j : Site) :
    MeasurableSet (tile Λ u s j) :=
  hΛ.inter (measurableSet_eq_fun (show Measurable (grid u s) by unfold grid; fun_prop)
    measurable_const)

def loss (m n ℓ θ u : ℝ) (x : Fin N → Plane) (s : ℝ) :=
  pairs (attraction m n) u x s + θ * ∑ i, hit ℓ u (x i) s

private lemma row_loss (m n τ μ : ℝ) (ht : 0 ≤ θ) (hb : 0 < β) (hl : 0 < ℓ) (hu : 0 < u)
    (Y : Set Plane) (V : Plane → ℝ) {X : Finset Plane} (hX : (X : Set Plane) ⊆ Λ)
    (x : Plane) (s : ℝ) :
    let W := X.filter (· ∈ tile Λ u s (grid u s x))
    μ - β*V x + θ*β*bad ℓ τ Y X x - β/2 * (∑ y ∈ X, Gen.V m n ‖x-y‖) -
      β * ((∑ y ∈ X, attraction m n (x-y) * splitCost u x y s) + θ*hit ℓ u x s) ≤
    μ - β*V x + θ*β*bad ℓ τ Y W x - β/2 * (∑ y ∈ W, Gen.V m n ‖x-y‖) := by
  intro W
  have htest : bad ℓ τ Y X x ≤ bad ℓ τ Y W x + hit ℓ u x s := by
    unfold hit splitCost
    split
    · rename_i he
      have h₁ : HexS ℓ τ ((W : Set Plane) ∪ Y) x → HexS ℓ τ ((X : Set Plane) ∪ Y) x := by
        apply Low.HexS.of_subset
        · exact union_subset_union (fun _ h => (Finset.mem_filter.mp h).1) (Subset.refl _)
        · rintro y (hy|hy) hd
          · exact Or.inl (Finset.mem_filter.mpr ⟨hy,hX hy,test_uncut hl hu _ _ hd he⟩)
          exact Or.inr hy
      unfold bad
      split_ifs <;> norm_num
      tauto
    · unfold bad; split_ifs <;> norm_num
  have hpair : (∑ y ∈ W, Gen.V m n ‖x-y‖) ≤ (∑ y ∈ X, Gen.V m n ‖x-y‖) +
      2 * ∑ y ∈ X, attraction m n (x-y) * splitCost u x y s := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_filter]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases he : grid u s x = grid u s y
    · simp [tile,splitCost,hX hy,he]
    simp only [tile,mem_ofPred_eq,hX hy,true_and,ite_eq_right (Ne.symm he),splitCost,ite_eq_right he,
      attraction,mul_one]
    linarith [le_max_right 0 (-Gen.V m n ‖x-y‖),le_max_left 0 (-Gen.V m n ‖x-y‖)]
  linarith only [mul_le_mul_of_nonneg_left htest (mul_nonneg ht hb.le),
    mul_le_mul_of_nonneg_left hpair hb.le]

lemma split_score (m n τ μ : ℝ) (ht : 0 ≤ θ) (hb : 0 < β) (hl : 0 < ℓ) (hu : 0 < u)
    (Y : Set Plane) (V : Plane → ℝ) {x : Fin N → Plane} (hx : Function.Injective x)
    (hX : ∀ i, x i ∈ Λ) (hJ : ∀ y ∈ Λ, grid u s y ∈ J) :
    score m n β ℓ τ θ μ Y V (im x) - β * loss m n ℓ θ u x s ≤
      ∑ j ∈ J, score m n β ℓ τ θ μ Y V ((im x).filter (· ∈ tile Λ u s j)) := by
  let X := im x
  let W := fun j => X.filter (· ∈ tile Λ u s j)
  let f := fun j z => μ-β*V z+θ*β*bad ℓ τ Y (W j) z-β/2*(∑ y ∈ W j,Gen.V m n ‖z-y‖)
  have hsub : (X : Set Plane) ⊆ Λ := by
    intro z hz; obtain ⟨i,rfl⟩ := Low.mem_im.mp hz; exact hX i
  have e : ∑ j ∈ J, (∑ z ∈ W j, f j z) = ∑ z ∈ X, f (grid u s z) z := by
    simp only [W,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [tile,mem_ofPred_eq,hsub hz,true_and,Finset.sum_ite_eq,hJ z (hsub hz),ite_true]
  have h₁ := Finset.sum_le_sum (s := X) fun z _ => row_loss m n τ μ ht hb hl hu Y V hsub z s
  change _ ≤ ∑ j ∈ J, ∑ z ∈ W j, f j z
  rw [e]
  refine le_trans (le_of_eq ?_) h₁
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold score loss pairs
  simp only [X,Low.im,Finset.sum_image hx.injOn]

end LJ.Exp.Finite.Exact
