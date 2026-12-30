import LJExp.Deformation.Gap.Penalty

/-! # Independent-edge coercivity on every auxiliary torus

The truncation index `N` and the Fourier period `M` are independent.
Each offset has its own edge field. The penalty tests concatenation
whenever the two offsets and their sum are in the box.
-/

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu cross)

variable {m n ℓ c : ℝ} {M N : ℕ} [NeZero M]

lemma mixed (u v : Tor M → Plane) (a b : Fin 2) :
    ∑ ψ : Mode M, (realMode ψ u a * realMode ψ v b + imagMode ψ u a * imagMode ψ v b) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, u i a * v i b := by
  have h (ψ : Mode M) : coeff ψ u a * conj (coeff ψ v b) =
      ∑ i, ∑ j, ψ (i-j) * ((u i a : ℂ) * (v j b : ℂ)) := by
    rw [coeff,coeff,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
    ring
  have he : ∑ ψ : Mode M, coeff ψ u a * conj (coeff ψ v b) =
      (Fintype.card (Tor M) : ℂ) * ∑ i, (u i a : ℂ) * (v i b : ℂ) := by
    simp only [h]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
  have he' := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
    mul_neg,sub_neg_eq_add] at he'
  exact he'

lemma parseval_bf (u : Tor M → Plane) (A : Mat) :
    ∑ ψ : Mode M, (bf A (realMode ψ u) (realMode ψ u) +
      bf A (imagMode ψ u) (imagMode ψ u)) =
    (Fintype.card (Tor M) : ℝ) * ∑ i, bf A (u i) (u i) := by
  simp only [bf, ← sum_add_distrib, ← add_mul]
  rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul,← sum_mul,mixed,mul_assoc]

lemma parseval_cross (u v : Tor M → Plane) :
    ∑ ψ : Mode M, (cross (realMode ψ u) (realMode ψ v) + cross (imagMode ψ u) (imagMode ψ v)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, cross (u i) (v i) := by
  simp only [cross,sub_add_sub_comm,sum_sub_distrib,mixed,mul_sub]

def atSite (p : Site → Tor M → Plane) (i : Tor M) (v : Site) := p v i
def atMode (p : Site → Tor M → Plane) (ψ : Mode M) (v : Site) := coeff ψ (p v)

lemma parseval_symbol (m n ℓ c : ℝ) (N : ℕ) (p : Site → Tor M → Plane) :
    ∑ ψ : Mode M, symbol m n ℓ N c (atMode p ψ) =
    (Fintype.card (Tor M) : ℝ) * ∑ i, augmented m n ℓ N c (atSite p i) := by
  have h₁ :
      ∑ ψ : Mode M, (elastic m n ℓ N (re ∘ atMode p ψ) + elastic m n ℓ N (im ∘ atMode p ψ)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, elastic m n ℓ N (atSite p i) := by
    simp only [elastic,← sum_add_distrib]
    rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
    exact sum_congr rfl fun v _ => parseval_bf (p v.1) (H m n ℓ v)
  have h₂ : ∑ ψ : Mode M, (wedge (re ∘ atMode p ψ) + wedge (im ∘ atMode p ψ)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, wedge (atSite p i) := by
    simp only [wedge,← sum_add_distrib]
    rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
    exact sum_congr rfl fun a _ => parseval_cross (p (eu a)) (p (eu (a+1)))
  have h₃ : ∑ ψ : Mode M, (unitSq (re ∘ atMode p ψ) + unitSq (im ∘ atMode p ψ)) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, unitSq (atSite p i) := by
    simp only [unitSq,← sum_add_distrib]
    rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simpa only [bf_one] using! parseval_bf (p (eu a)) 1
  simp only [symbol_eq,augmented,sum_sub_distrib,sum_add_distrib,← mul_sum] at h₁ h₂ h₃ ⊢
  linarith only [h₁,congrArg (areaCoeff m n ℓ N * ·) h₂,congrArg (c * ·) h₃]

def failure (p : Site → Tor M → Plane) (v w : Site) (i : Tor M) :=
  p (v+w) i - (p v i + p w (i+offset M v))

def cost (N : ℕ) (p : Site → Tor M → Plane) (i : Tor M) :=
  ∑ v ∈ box N, ∑ w ∈ box N, if v+w ∈ box N then ‖failure p v w i‖^2 else 0

lemma defect_eq (p : Site → Tor M → Plane) (ψ : Mode M) (v w : Site) (a : Fin 2) :
    defect (wave ψ) (atMode p ψ) v w a = coeff ψ (failure p v w) a := by
  have he : ∑ i, ψ i * (p w (i+offset M v) a : ℂ) = phase (wave ψ) v * coeff ψ (p w) a := by
    rw [phase,← eval_char,show offset M (-v) = -offset M v by ext <;> simp [offset],coeff,mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (offset M v)) _ _ fun i => ?_
    rw [Equiv.coe_addRight,← mul_assoc,← ψ.map_add_eq_mul,
      show -offset M v + (i+offset M v) = i by abel]
  simp only [defect,atMode,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← he]
  simp only [coeff,failure,PiLp.sub_apply,PiLp.add_apply,Complex.ofReal_sub,Complex.ofReal_add,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

lemma parseval_failure (p : Site → Tor M → Plane) (v w : Site) :
    ∑ ψ : Mode M, ∑ a, Complex.normSq (defect (wave ψ) (atMode p ψ) v w a) =
    (Fintype.card (Tor M) : ℝ) * ∑ i, ‖failure p v w i‖^2 := by
  have h := parseval_bf (failure p v w) 1
  simp only [bf_one] at h
  rw [← h]
  refine sum_congr rfl fun ψ _ => ?_
  simp only [defect_eq,Complex.normSq_apply,Fin.sum_univ_two,norm_two,realMode,imagMode]
  ring

lemma parseval_cost (N : ℕ) (p : Site → Tor M → Plane) :
    ∑ ψ : Mode M, penalty N (wave ψ) (atMode p ψ) =
      (Fintype.card (Tor M) : ℝ) * ∑ i, cost N p i := by
  unfold penalty cost
  rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm,sum_comm (s := univ (α := Tor M)),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : v+w ∈ box N
  · simp only [ite_eq_left h,parseval_failure]
  · simp [h]

lemma restrict_symbol (hN : 1 ≤ N) (F : Site → Amp) (k : Wave) :
    let G := read (N := N) (fun v => F v.1)
    symbol m n ℓ N c G = symbol m n ℓ N c F ∧ penalty N k G = penalty N k F := by
  intro G
  have h (v) (hv : v ∈ box N) : G v = F v := by simp [G,read,hv]
  refine ⟨congrArg₂ (· + ·) (aug_eq hN fun v hv => congrArg re (h v hv))
    (aug_eq hN fun v hv => congrArg im (h v hv)),?_⟩
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  by_cases h' : v+w ∈ box N
  · simp [defect,h',h _ h',h _ hv,h _ hw]
  · simp [h']

/-- Coercivity on independent edge vectors, for every torus period. -/
theorem independent_edges (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℝ, 0 < K ∧
      ∀ (M : ℕ) [NeZero M] (p : Site → Tor M → Plane),
        0 ≤ ∑ i, (augmented m n ℓ N c (atSite p i) + K * cost N p i) := by
  obtain ⟨c,hc,h⟩ := edge_symbol hn hm hl ha
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N h hN
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro M inst p
  have hh (ψ : Mode M) : 0 ≤ symbol m n ℓ N c (atMode p ψ) + K * penalty N (wave ψ) (atMode p ψ) := by
    have hk : wave ψ ∈ cell :=
      ⟨⟨(Complex.neg_pi_lt_arg _).le,(Complex.neg_pi_lt_arg _).le⟩,
        Complex.arg_le_pi _,Complex.arg_le_pi _⟩
    have he := h _ hk (fun v => atMode p ψ v.1)
    obtain ⟨ha,hb⟩ := restrict_symbol (m := m) (n := n) (ℓ := ℓ) (c := c) hN (atMode p ψ) (wave ψ)
    rwa [ha,hb] at he
  have hs := sum_nonneg (s := univ) (fun ψ _ => hh ψ)
  rw [sum_add_distrib,← mul_sum,parseval_symbol,parseval_cost,mul_left_comm K,← mul_add] at hs
  rw [sum_add_distrib,← mul_sum]
  exact nonneg_of_mul_nonneg_right hs (by positivity)

end LJ.Exp.Deformation.Gap
