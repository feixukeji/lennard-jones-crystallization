import LJExp.Atlas.Pressure.Coercive

/-! # The interior estimate with free choice of the Young parameter -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane} {q R : ℝ}
  {M L A N : ℕ} [NeZero M] {m n κ β ℓ B C r t c ε D b : ℝ} {χ : ℝ → ℝ}
  {z : Flag I}

def discrepancy (s : Stars (Gap.far K y R) q y) (z : Flag I)
    (T : (J → Plane) →L[ℝ] (I → Plane)) (M : ℕ) [NeZero M] (x : Pair J (Tor M)) :=
  field s z (T (left x)) - periodic M (right x)

private lemma absorb {d g h l p u v w : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (he : 0 ≤ D) (habs : r ≤ t+D)
    (h₁ : c*g ≤ l + B*w) (h₂ : 1/2*l ≤ d+h+r*p)
    (hp : p ≤ u) (hu : 0 ≤ u) (hv : v ≤ u) (hw : u ≤ w) :
    c*g + 2*t*v ≤ 2*h+2*(d+2*t*u)+(B+2*D)*w := by
  have ha := (mul_le_mul_of_nonneg_left hp hr).trans (mul_le_mul_of_nonneg_right habs hu)
  linarith only [h₁,h₂,ha,mul_le_mul_of_nonneg_left hv ht.le,mul_le_mul_of_nonneg_left hw he]

set_option maxHeartbeats 900000 in
theorem interior (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hz : deep K y z.1 (100*(3*L:ℕ)+40))
    (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (hlock : ∀ x, Labels.Locked K (T x))
    (E : Chart (Square (3*L)) J)
    (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
    (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm)
    (hM : 16*(3*L) ≤ M) {μ : Measure (Pair J (Tor M))}
    (hn : 2 < n) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hl : 0 < ℓ)
    (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (ht : 0 < t)
    (hw : ∀ v : NZ, (∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖) ∧
      ∀ X Y x y : Plane, X-Y = x-y → ∀ r s : ℝ,
        let W := work m n χ κ β ℓ v
        let d := r^2 • x-s^2 • y
        let w := r • x-s • y
        Q m n ℓ v w - ε * (Vibration.wt n v * ‖w‖^2) -
          B*Vibration.wt n v*(r-s)^2*(‖x‖^2+‖y‖^2) ≤ W X d - W Y d)
    (h₁ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖Intrinsic.step s (T (left x)) j v.1‖^2)
      (C*scale v))
    (h₂ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖diff (right x) v.1 j‖^2) (C*scale v))
    (h₃ : ∀ p b, ZeroMean μ (score E (torChart hM)
      (model m n χ κ β ℓ M s T) (Kper m n χ κ β ℓ M) t p b))
    (hN : 1 ≤ N) (hL : A+1+2*N ≤ L)
    (hg : ∀ u : Tor M → Plane, c * gradSq u ≤ partForm m n ℓ ε N u)
    (hr : 0 < r) (hD : 0 ≤ D) (habs : 2*B*loss n (cut M \ cut N)*r ≤ t+D/(N:ℝ)^2)
    (hmean : b = 0 ∨ b * (∑ i, weights L A N i) = 1) :
    ∃ H, Mean μ H (100*B*C*loss n (cut M \ cut N)*(L:ℝ)^2/r) ∧
      ∀ x, let W := discrepancy s z T M x
           let Z := shift L A N b W
           c * G (Gap.box A) W + 2*t*sq (Gap.box A) Z ≤ H x +
             (2*B*weightSum n+2*D)/(N:ℝ)^2 * sq (Gap.box (A+1+2*N)) Z := by
  obtain ⟨H,hH,h⟩ := remainder s hs hq hR hz e T he hT hlock E hi hf hM
    (by omega) hχ hk hk' hb hl hB hC (fun v => (hw v).1) h₁ h₂ (by omega : N ≤ L) hr
  have hz' := h₃ (weights L A N) b
  have hscore : Mean μ (score E (torChart hM) (model m n χ κ β ℓ M s T)
      (Kper m n χ κ β ℓ M) t (weights L A N) b) 0 := ⟨hz'.1,hz'.2.le⟩
  refine ⟨_,((hH.mul (by norm_num : (0:ℝ) ≤ 2)).add
    (hscore.mul (by norm_num : (0:ℝ) ≤ 2))).mono (le_of_eq (by ring)),?_⟩
  intro x W Z
  have e₁ : delta E (torChart hM) x = restrict (3*L) W := by
    funext a
    rw [delta,chart_read s e T hT hi hf]; rfl
  have e₂ : probe (weights L A N) b (restrict _ W) = restrict _ (push A N Z) := rfl
  have e₃ : ∑ i : Square (3*L), ⟪restrict _ (push A N Z) i, restrict _ W i⟫ =
      sq (Gap.box (3*L)) (damp A N Z) := shift_orth W hmean
  simp only [score,e₁,e₂,e₃,add_div,mul_div_assoc (2:ℝ) D]
  have h₄ := short_lower hM hN hL hn hB hc hg (fun v => (hw v).2)
    (field s z (T (left x))) (periodic M (right x)) (origin L A N b W)
  have h₅ := h x (push A N Z) (push_support (by omega) _)
  have h₆ := loss_nn n (cut M \ cut N)
  exact absorb ht (by positivity) (by positivity) habs h₄ h₅
    (push_le A N L Z) (sq_nn _ _) (inner_le_damp hN (by omega) Z) (damp_le (by omega) Z)

end LJ.Exp.Atlas.Pressure
