import LJExp.Atlas.Jets

/-! # Global first-order comparison before integration -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec pack dim)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q n ℓ A B ε D β κ : ℝ} {χ : ℝ → ℝ} {L : Response} {M : ℕ} (s : Stars P q y)

def first (F : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (M : ℕ) (u : I → Plane) :=
  1/12*∑ z, ∑ v ∈ cut M, linear s F ℓ L z v u

def expense [DecidableEq I] (K : I → Prop) (n ℓ D ε : ℝ) (M : ℕ) (u : I → Plane) :=
  price D ε ℓ/12 * (∑ z, ∑ v ∈ cut M, pay s K n ℓ z v u) +
  (D+D^2/ε) * (∑ i, ∑ j ∈ univ.erase i, extraPay K y n u i j)

def physicalMetric (T : Vec (dim J) →L[ℝ] (I → Plane)) (w : Vec (dim J)) :=
  shortSq y (physical s (T w))

lemma six_copies (f : I → ℝ) : (∑ z : Flag I, f z.1) = 6*∑ i, f i := by
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ _ : Fin 6, f i) = _
  simp [mul_sum]

omit [Fintype I] in
lemma locked_physical {u : I → Plane} (hu : Labels.Locked K u) :
    Labels.Locked K (physical s u) := by
  intro i hi
  rw [physical,hu i hi,map_zero]

variable {N : ℕ} {Y : Fin N → Plane}

set_option maxHeartbeats 600000 in
theorem joint_bound {P K : Fin N → Prop} {m : ℝ} (hn : 2 < n) (hl : 0 < ℓ)
    (he : 0 < ε) (hB : 0 < B) (hD : B * multiplier n ≤ D) (ha : A ≤ D)
    (h : uniform (Wz m n χ κ β) n ℓ B)
    (hx : Expansion (Wz m n χ κ β) n ℓ A L)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hβ : 0 < β)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖Gen.resc ℓ Y i-Gen.resc ℓ Y j‖)
    (hq : q ≤ 1/10000) (hp : ∀ i, ¬K i → ¬P i) (hb : Buffered P (Gen.resc ℓ Y))
    (hb' : Buffered K (Gen.resc ℓ Y))
    (hM : ∀ i j, 20 * length (Gen.resc ℓ Y) i j ≤ M)
    (s : Stars P q (Gen.resc ℓ Y)) (T : (J → Plane) →L[ℝ] (Fin N → Plane))
    (ht : ∀ x, Labels.Locked K (T x)) (x w : Vec (dim J)) :
    let F := Euclidean.lift (model m n χ κ β ℓ M s T)
    let G := Euclidean.lift (actual m n χ κ β Y s T)
    let W := Wz m n χ κ β
    let U := pulled T
    tangent F x w - tangent G x w + first s W ℓ L M (U x) +
      responseSum s K U M W ℓ x w / 12 ≤
      expense s K n ℓ D ε M (U x) +
        ε*multiplier n/2*formCost n*physicalMetric s U w := by
  intro F G W U
  let y := Gen.resc ℓ Y
  let u := U x
  let v := U w
  let a := physical s u
  let b := physical s v
  have hy : Function.Injective Y := by
    intro i j eq
    by_contra hne
    have hh := hs i j hne
    rw [Gen.resc,Gen.resc,eq,sub_self,norm_zero] at hh
    exact (half_pos aLJ_pos).not_ge hh
  have h₀ := sum_le_sum (s := univ) fun z _ =>
    row_bound hn hl he hB hD ha h hx hs hq hp hb hM s z u v
  have hdec : (fun a b : Fin N => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  have heq (i : Fin N) : @Finset.erase (Fin N) (fun a b => Classical.propDecidable (a=b))
      univ i = univ.erase i :=
    congrArg (fun h : DecidableEq (Fin N) => @Finset.erase (Fin N) h univ i) hdec
  simp only [heq] at h₀
  have e : ∑ z, ∑ r ∈ cut M, rest s K W ℓ L z r u v =
      12*tangent F x w + 12*first s W ℓ L M u + responseSum s K U M W ℓ x w := by
    unfold F
    rw [model_tangent s m n hχ hk hk' hβ hl,responseSum_apply,first]
    simp only [rest,sum_add_distrib,W,u,v,U]
    ring
  have h₁ :
      12*tangent G x w = 6*(∑ i, ∑ j ∈ univ.erase i, entry Y W a b i j) := by
    unfold G
    rw [actual_tangent s m n hχ hk hk' hβ hy]
    change 12*(1/2*(∑ i, ∑ j ∈ univ.erase i, entry Y W a b i j)) = _
    ring
  have h₂ : (∑ i, ∑ j ∈ univ.erase i, edgeForm y n b i j) ≤
      formCost n*physicalMetric s U w := by
    have ht' : Labels.Locked K b := locked_physical s (ht _)
    refine le_trans (le_of_eq ?_) (physical_bound hn hs hb' ht')
    exact sum_congr rfl fun i _ => sum_congr (by ext j; simp) (fun _ _ => rfl)
  let Ψ := fun i => ∑ j ∈ univ.erase i, (entry Y W a b i j +
    ε*multiplier n*edgeForm y n b i j + 2*(D+D^2/ε)*extraPay K y n u i j)
  change ∑ z, ∑ r ∈ cut M, rest s K W ℓ L z r u v ≤
    ∑ z, ((∑ r ∈ cut M, price D ε ℓ*pay s K n ℓ z r u) + Ψ z.1) at h₀
  rw [e,sum_add_distrib,six_copies Ψ] at h₀
  simp only [Ψ,sum_add_distrib,← mul_sum] at h₀
  change tangent F x w - tangent G x w + first s W ℓ L M u + responseSum s K U M W ℓ x w/12 ≤
    expense s K n ℓ D ε M u + _
  have hm := zero_le_one.trans (multiplier_one hn)
  unfold expense
  change 12*tangent F x w + 12*first s W ℓ L M u + responseSum s K U M W ℓ x w ≤
      price D ε ℓ*(∑ z, ∑ r ∈ cut M, pay s K n ℓ z r u) + 6 *
      ((∑ i, ∑ j ∈ univ.erase i, entry Y W a b i j) +
      ε*multiplier n*(∑ i, ∑ j ∈ univ.erase i, edgeForm (Gen.resc ℓ Y) n b i j) +
      2*(D+D^2/ε)*(∑ i, ∑ j ∈ univ.erase i, extraPay K (Gen.resc ℓ Y) n u i j)) at h₀
  unfold y at h₂
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg he.le hm)]

end LJ.Exp.Atlas
