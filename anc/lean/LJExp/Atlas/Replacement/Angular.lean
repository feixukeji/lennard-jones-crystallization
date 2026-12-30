import LJExp.Atlas.Replacement.Metric

/-! # Controlling the angular term with the torus force covariance -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack potential prob)

variable {I : Type} {y : I → Plane} {P K : I → Prop} {q n ℓ t c b B : ℝ}
  {N M L : ℕ} [NeZero N] [NeZero M] {S : Finset (Site × NZ)}
  (s : Stars P q y) (z : Flag I)

def testMap (N L : ℕ) (i : Site × NZ) : (Tor N → Plane) →L[ℝ] Plane :=
  (twist s (Gap.move s i.1 z) i.2).comp (ev (addr N L (i.1+i.2.1)))

def localCost (K : I → Prop) (ℓ : ℝ) (i : Site × NZ) :=
  cost s K ℓ (Gap.move s i.1 z) i.2

def bill (K : I → Prop) (ℓ n : ℝ) (S : Finset (Site × NZ)) :=
  ∑ i ∈ S, Vibration.wt n i.2 * localCost s z K ℓ i

lemma bill_nn (K : I → Prop) (ℓ n : ℝ) (S : Finset (Site × NZ)) :
    0 ≤ bill s z K ℓ n S :=
  sum_nonneg fun _ _ => mul_nonneg (wt_pos _ _).le (cost_nn ..)

def torque (W : Plane → Plane → ℝ) (ℓ : ℝ)
    (i : Site × NZ) (x a : Plane) :=
  fderiv ℝ (W (triPoint ℓ i.2.1)) x (twist s (Gap.move s i.1 z) i.2 a)

lemma test_bound (K : I → Prop) (ℓ : ℝ) (hn : N ≤ M) (L : ℕ) (i : Site × NZ)
    (u : Tor N → Plane) :
    ‖testMap s z N L i u‖^2 ≤
      32*Pinned.H M*localCost s z K ℓ i*metric M (addr N L 0) u := by
  rw [testMap,ContinuousLinearMap.comp_apply,twist_norm,mul_pow]
  let a := Gap.move s i.1 z
  have h : angle s a i.2 ^ 2 ≤ localCost s z K ℓ i := by
    unfold localCost cost a
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (by split <;> norm_num)
  have := cost_nn s K ℓ a i.2
  exact (mul_le_mul h (point_metric hn (addr N L 0) u (addr N L (i.1+i.2.1)))
    (sq_nonneg _) this).trans_eq (by ring)

def angular (W : Plane → Plane → ℝ) (ℓ : ℝ) (S : Finset (Site × NZ))
    (u : Tor M → Plane) (A : Site → Plane) :=
  ∑ i ∈ S, torque s z W ℓ i (diff u i.2.1 (offset M i.1)) (A (i.1+i.2.1))

theorem angular_bound (K : I → Prop) (hn : 2 < n) (hm : N = 4*L) (hM : 16*L ≤ M)
    (hS : inside M L S) {F : (Tor M → Plane) → ℝ} (ht : 0 < t) (hc : 0 < c)
    (hk : Euclidean.SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x)
    (hp : Pinned.Moments (potential F t) b)
    {W : Plane → Plane → ℝ} (hf : Forces W n ℓ B) (hB : 0 ≤ B) :
    ∃ (U : (Tor N → Plane) →L[ℝ] ℝ) (Z : Vec (dim (Tor M)) → ℝ),
      Mean (prob (potential F t)) Z (16*B^2*(weightSum n/c)*Pinned.H M*bill s z K ℓ n S) ∧
      ∀ (v : Vec (dim (Tor M))) (A : Site → Plane),
      |angular s z W ℓ S ((pack (Tor M)).symm v) A - U (folded N L A)| ≤
        16*Pressure.G (Gap.box L) A + (Pinned.H M)⁻¹*‖A 0‖^2 + Z v := by
  have hn' : N ≤ M := by omega
  obtain ⟨d,E,hE⟩ := metric_basis hn' (addr N L 0)
  let a := fun i => 32*Pinned.H M*localCost s z K ℓ i
  let w := fun i : Site × NZ => Vibration.wt n i.2
  let ψ := fun i : Site × NZ => W (triPoint ℓ i.2.1)
  have h₁ (i) (_ : i ∈ S) : 0 ≤ a i :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (Pinned.H_one M))) (cost_nn ..)
  have h₂ (i) (_ : i ∈ S) (u) : ‖testMap s z N L i u‖^2 ≤ a i*‖E u‖^2 := by
    rw [hE]; exact test_bound s z K ℓ hn' L i u
  obtain ⟨U,Z,hi,hz,hu⟩ := force_trace (t := S) (w := w) (ψ := ψ) (D := torDiff M)
    hk (Euclidean.gibbs hp) (fun _ _ => (wt_pos _ _).le) hB (fun i _ => hf i.2)
    (div_nonneg (weightSum_nonneg n) hc.le) (tor_metric hn hM hS ht hc hk hg)
    E (testMap s z N L) a h₁ h₂ one_pos
  refine ⟨U,Z,⟨hi,hz.trans_eq ?_⟩,?_⟩
  · have eq : ∑ i ∈ S, w i*a i = 32*Pinned.H M*bill s z K ℓ n S := by
      rw [bill,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold w a; ring
    rw [eq]; ring
  intro v A
  have h := hu v (folded N L A)
  have e₀ : folded N L A (addr N L 0) = A 0 := congrArg A (fold_addr hm (by simp [Gap.mem_box]))
  rw [one_mul,hE,metric,e₀] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add (fold_energy hm A) le_rfl) le_rfl))
  congr 2
  rw [angular,stressMap,_root_.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [ContinuousLinearMap.comp_apply,testMap,ContinuousLinearMap.comp_apply]
  have e : ev (addr N L (i.1+i.2.1)) (folded N L A) = A (i.1+i.2.1) := by
    change A (Pressure.folding L (addr N L (i.1+i.2.1))) = _; rw [fold_addr hm (hS i hi).2.1]
  rw [e]; rfl

end LJ.Exp.Atlas.Replacement
