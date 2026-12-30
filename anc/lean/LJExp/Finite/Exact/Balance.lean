import LJExp.Finite.Exact.FrozenProduct
import LJExp.Finite.Exact.Closed

/-! # The pressure and surface terms of a product of squares -/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open Dictionary
open Pinned (ee ee_mono)

variable {m n t tp β u σ κ J F : ℝ} {χ : ℝ → ℝ}

lemma field_upper (hn : 2 < n) (hm : n < m) (hβ : 1 ≤ β) (hu : 1 ≤ u)
    (ht : t ∈ Icc 1 tp) (hJ : 0 < J) (hF : 0 < F) (hσ : σ ≤ J)
    (hf : |fBeta m n χ κ β (ell m n t)| ≤ F) :
    field m n χ κ β t u σ ≤ β*(muT m n tp + J + F + 1) := by
  have hm' : 0 < m := by linarith
  have hβ' := zero_lt_one.trans_le hβ
  have h₁ : muT m n t ≤ muT m n tp := sub_nonneg.mp
    (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)) (muT_rate hn hm ht.1 ht.2))
  unfold field Comparison.siteFree
  unfold muT at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ hβ'.le, (abs_le.mp hf).1,hσ,
    Real.log_le_sub_one_of_pos hβ',show 0 ≤ 2/u by positivity,
    le_mul_of_one_le_left hF.le hβ,le_mul_of_one_le_left hJ.le hβ]

private lemma budget {N k ρ g A a d : ℝ}
    (hN : 0 ≤ N) (hk : 0 ≤ k) (hu : 1 ≤ u) (hb : 1 ≤ β)
    (ha : 0 < a) (hρ : a ≤ ρ) (hd : 0 < d) (hA : 0 ≤ A)
    (hg : 0 ≤ g) (hg' : g ≤ A*β) (h : k*(ρ*u^2) ≤ N) (n : ℝ) :
    k*(g*(ρ*(u+d)^2)+u+1) ≤ g*N + (A*(2*d+d^2)+2/a)*β*N*bn n u := by
  have hu' := zero_lt_one.trans_le hu
  have hb' := zero_lt_one.trans_le hb
  have hρ' := ha.trans_le hρ
  have h₁ : k*ρ*u ≤ N * bn n u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (inv_le_bn n hu) hN)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hu']
    linarith only [h]
  have h₂ : k*(u+1) ≤ (2/a)*β*(k*ρ*u) := by
    have h₃ : k*(u+1) ≤ 2*(k*u) := by linarith [mul_le_mul_of_nonneg_left hu hk]
    refine h₃.trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left (hρ.trans (le_mul_of_one_le_left hρ'.le hb))
      (show 0 ≤ k*u by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ g from hg)
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul hg' (le_mul_of_one_le_right (sq_nonneg d) hu) (sq_nonneg d) (by positivity))
    (show 0 ≤ k*ρ by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hg' (show 0 ≤ k*ρ*u*d by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (A*(2*d+d^2)+2/a)*β by positivity)
  linarith only [h₂,h₃,h₄,h₅,h₆]

theorem pressure_budget (hn : 2 < n) (hm : n < m) (htp : 1 < tp) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 1 tp, ∀ β : ℝ, 1 ≤ β → ∀ σ ∈ Icc 0 J,
    ∀ u : ℝ, 1 ≤ u → ∀ N k : ℝ, 0 ≤ N → 0 ≤ k → k*(rT m n t*u^2) ≤ N →
      k*(pressureTerm m n β t u σ + u + 1) ≤
        (β*gT m n t+σ)*N + C*β*N*bn n u := by
  let G := muT m n tp - Gen.e m n
  have hm' : 0 < m := by linarith
  have h₁ {s v : ℝ} (hs : 1 ≤ s) (hsv : s ≤ v) : muT m n s ≤ muT m n v :=
    sub_nonneg.mp <| le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hsv))
      (muT_rate hn hm hs hsv)
  have hG : 0 ≤ G := sub_nonneg.mpr ((muT_one hn hm).symm.le.trans (h₁ le_rfl htp.le))
  let a := rT m n 1
  let d := Comparison.collar m n
  have ha : 0 < a := rT_pos hn hm one_pos
  have hd : 0 < d := Comparison.collar_pos _ _
  refine ⟨(G+J)*(2*d+d^2)+2/a,by positivity,?_⟩
  intro t ht β hb σ hσ u hu N k hN hk h
  have hg : gT m n t ≤ G := by
    have h₂ := h₁ ht.1 ht.2
    have h₃ : Gen.e m n ≤ eT m n t := by
      rw [← latEnergy_ell hn hm (zero_lt_one.trans_le ht.1)]
      by_cases he : ell m n t = Gen.spacing m n
      · rw [he]; exact le_rfl
      exact ((Gen.spacingFacts m n hn hm).2.2.1 _ (ell_pos hn hm (zero_lt_one.trans_le ht.1)) he).le
    unfold G; unfold muT at h₂ ⊢; linarith
  have hb' := zero_lt_one.trans_le hb
  refine budget hN hk hu hb ha (Reference.rho_mono hn hm one_pos ht.1) hd
    (by positivity : 0 ≤ G+J) (add_nonneg (mul_nonneg hb'.le (gT_nonneg hn hm ht.1)) hσ.1)
    ?_ h n
  linarith only [mul_le_mul_of_nonneg_left hg hb'.le,hσ.2,le_mul_of_one_le_left hJ.le hb]

lemma power_cap {α α' : ℝ} (ha : 0 < α) (ha' : α ≤ α') (hb : 1 ≤ β) (short : Bool) :
    cap α (power short β) ≤ cap α' (power short β) ∧
    cap α (power short β) ≤ Real.exp (α*β) := by
  have hb' := zero_lt_one.trans_le hb
  have hp : 0 ≤ power short β := by unfold power; split <;> positivity
  have hp' : power short β ≤ β := by
    unfold power
    split
    · exact Real.sqrt_le_iff.mpr ⟨hb'.le,by nlinarith⟩
    exact le_rfl
  exact ⟨Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha' hp))),
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp' ha.le))⟩

lemma band_mono {θ τ τ' ℓ : ℝ} (hb : 0 < β) (hθ : 0 < θ) (ht : τ' ≤ τ)
    (L E : ℝ) (S : Finset Site) (Λ : Set Plane) :
    let U := frozenE m n ℓ S (N := S.card)
    let Z := fun v => rewardOn β θ Λ U (frozenHex ℓ v S)
      (band β (frozenRef m n ℓ S) L E U (frozenHex ℓ v S))
    Z τ ≤ Z τ' := by
  intro U Z
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  have h : frozenHex ℓ τ S x ≤ frozenHex ℓ τ' S x := by
    let y := Gen.resc ℓ (Local.withFrozen ℓ S x)
    let P := fun (v : ℝ) (i : Fin S.card) => ¬ Local.Hexagonal v y (Sum.inl i)
    let g := fun i : {i // P τ i} =>
      (⟨i.val,fun ⟨ν,hν⟩ => i.2 ⟨ν,Labels.relax hν ht⟩⟩ : {i // P τ' i})
    exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g fun _ _ e =>
      Subtype.ext (congrArg (fun i : {i // P τ' i} => i.val) e))
  by_cases hs : x ∈ band β (frozenRef m n ℓ S) L E U (frozenHex ℓ τ S)
  · rw [indicator_of_mem hs,indicator_of_mem
      (show x ∈ band β (frozenRef m n ℓ S) L E U (frozenHex ℓ τ' S) from
        ⟨hs.1,hs.2.trans_le h⟩)]
    exact ee_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (mul_pos hθ hb).le))
  rw [indicator_of_notMem hs]
  exact zero_le

end LJ.Exp.Finite.Exact
