import LJExp.Deformation.Gap.Cocycle

/-! # Strict positivity of the edge form on the kernel of circulation -/

open Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu cross)

variable {m n ℓ c : ℝ} {N : ℕ} {k : Wave} {F : Site → Amp}

def augmented (m n ℓ : ℝ) (N : ℕ) (c : ℝ) (f : Site → Plane) :=
  elastic m n ℓ N f + areaCoeff m n ℓ N * wedge f - c * unitSq f

def symbol (m n ℓ : ℝ) (N : ℕ) (c : ℝ) (F : Site → Amp) :=
  augmented m n ℓ N c (re ∘ F) + augmented m n ℓ N c (im ∘ F)

lemma aug_eq {f g : Site → Plane} (hN : 1 ≤ N) (h : ∀ v ∈ box N, f v = g v) :
    augmented m n ℓ N c f = augmented m n ℓ N c g := by
  have e (i) := h _ (box_unit hN i)
  have he : elastic m n ℓ N f = elastic m n ℓ N g :=
    sum_congr rfl fun v hv => by rw [h _ (box_cut hv)]
  simp only [augmented,he,wedge,unitSq,e]

lemma phase_neg (k : Wave) (v : Site) : phase k (-v) = conj (phase k v) := by
  simp only [phase,neg_neg,chS_eq,dotS_neg,← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg]

lemma phase_freq (k : Wave) (v : Site) : Complex.normSq (phase k v - 1) = freq k v := by
  rw [Complex.normSq_sub,phase,Complex.normSq_eq_norm_sq,norm_chS,Complex.normSq_one,
    map_one,mul_one,chS_re,dotS_neg,Real.cos_neg,freq]
  ring

lemma amp_quad (A : Mat) (z : ℂ) (x : Amp) :
    bf A (re (z • x)) (re (z • x)) + bf A (im (z • x)) (im (z • x)) =
    Complex.normSq z * (bf A (re x) (re x) + bf A (im x) (im x)) := by
  have e (a b : Fin 2) :
      re (z • x) a * re (z • x) b + im (z • x) a * im (z • x) b =
      Complex.normSq z * (re x a * re x b + im x a * im x b) := by
    simp [re,im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  simp only [bf, ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← add_mul,e,← add_mul,mul_assoc]

lemma wave_unit (k : Wave) (x : Amp) :
    unitSq (re ∘ oscillation k x) + unitSq (im ∘ oscillation k x) =
      (∑ i : Fin 6, freq k (eu i)) * (‖re x‖^2 + ‖im x‖^2) := by
  rw [unitSq,unitSq,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simpa only [bf_one,phase_freq] using! amp_quad 1 (phase k (eu i)-1) x

lemma wave_elastic (k : Wave) (x : Amp) :
    elastic m n ℓ N (re ∘ oscillation k x) + elastic m n ℓ N (im ∘ oscillation k x) =
      (∑ v ∈ cut N, freq k v.1 * Q m n ℓ v (re x)) +
      (∑ v ∈ cut N, freq k v.1 * Q m n ℓ v (im x)) := by
  rw [elastic,elastic,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_add]
  exact (amp_quad (H m n ℓ v) (phase k v.1-1) x).trans (by rw [phase_freq]; rfl)

lemma wave_wedge (k : Wave) (x : Amp) :
    wedge (re ∘ oscillation k x) + wedge (im ∘ oscillation k x) = 0 := by
  let w := fun (z t : ℂ) => cross (re (z • x)) (re (t • x)) + cross (im (z • x)) (im (t • x))
  have hw (z t : ℂ) : w (conj z) (conj t) = -w z t := by
    simp [w,cross,re,im,Complex.mul_re,Complex.mul_im]
    ring
  let f := fun i : Fin 6 => w (phase k (eu i) - 1) (phase k (eu (i+1)) - 1)
  have h (i : Fin 6) : f (i+3) = -f i := by
    have he : ∀ i : Fin 6, eu (i+3) = -eu i := by decide
    unfold f
    rw [add_right_comm i 3 1,he,he,phase_neg,phase_neg,← hw,map_sub,map_sub,map_one]
  rw [wedge,wedge,← sum_add_distrib]
  change ∑ i, f i = 0
  have he := Equiv.sum_comp (Equiv.addRight 3) f
  simp only [Equiv.coe_addRight,h,sum_neg_distrib] at he
  linarith

lemma unit_nn (f : Site → Plane) : 0 ≤ unitSq f := sum_nonneg fun _ _ => sq_nonneg _

lemma Compatible.unit_pos (h : Compatible N k F) (hN : 1 ≤ N)
    (hne : ∃ v ∈ box N, F v ≠ 0) : 0 < unitSq (re ∘ F) + unitSq (im ∘ F) := by
  by_contra! he
  have hzero (i : Fin 6) : F (eu i) = 0 := by
    have a (r : Amp → Plane) : ‖r (F (eu i))‖^2 ≤ unitSq (r ∘ F) :=
      single_le_sum (f := fun j => ‖r (F (eu j))‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have hr : re (F (eu i)) = 0 :=
      norm_eq_zero.mp (by nlinarith only [he,a re,unit_nn (im ∘ F)])
    have hi : im (F (eu i)) = 0 :=
      norm_eq_zero.mp (by nlinarith only [he,a im,unit_nn (re ∘ F)])
    funext j
    apply Complex.ext
    · exact congrArg (fun y : Plane => y j) hr
    · exact congrArg (fun y : Plane => y j) hi
  obtain ⟨v,hv,hv'⟩ := hne
  exact hv' (h.ext hN (G := fun _ => 0) (by intro _ _ _ _ _; simp)
    (hzero 0) (hzero 1) v hv)

lemma symbol_eq (m n ℓ : ℝ) (N : ℕ) (c : ℝ) (F : Site → Amp) :
    symbol m n ℓ N c F =
    (elastic m n ℓ N (re ∘ F) + elastic m n ℓ N (im ∘ F)) +
    areaCoeff m n ℓ N * (wedge (re ∘ F) + wedge (im ∘ F)) -
    c * (unitSq (re ∘ F) + unitSq (im ∘ F)) := by
  unfold symbol augmented; ring

theorem kernel_positive (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k F, Compatible N k F →
      (∃ v ∈ box N, F v ≠ 0) → 0 < symbol m n ℓ N c F := by
  obtain ⟨a,ha',h₁⟩ := affine_gap hn hm hl ha
  obtain ⟨b,hb,h₂⟩ := wave_gap hn hm hl ha
  let c := min a b / 2
  have hc := half_lt_self (lt_min ha' hb)
  refine ⟨c,half_pos (lt_min ha' hb),?_⟩
  filter_upwards [eventually_ge_atTop 1,h₁,h₂] with N hN hA hB k F h hne
  have hU := h.unit_pos hN hne
  by_cases h₀ : phase k ex = 1 ∧ phase k ey = 1
  · have hE := h.affine hN h₀.1 h₀.2
    have step (r : Amp → Plane)
        (hr : ∀ v ∈ box N, r (F v) = affine (r (F ex)) (r (F ey)) v) :
        (a-c)*unitSq (r ∘ F) ≤ augmented m n ℓ N c (r ∘ F) := by
      rw [aug_eq hN (f := r ∘ F) hr]
      have hu : unitSq (r ∘ F) = unitSq (affine (r (F ex)) (r (F ey))) :=
        sum_congr rfl fun i _ => by rw [Function.comp_apply,hr _ (box_unit hN i)]
      rw [hu,augmented]
      linarith only [hA (r (F ex)) (r (F ey))]
    have hac : c < a := hc.trans_le (min_le_left _ _)
    unfold symbol
    linarith only [step re (fun v hv => (hE v hv).1),step im (fun v hv => (hE v hv).2),
      mul_pos (sub_pos.mpr hac) hU]
  obtain ⟨x,hx⟩ := h.oscillatory hN h₀
  have hbc : c < b := hc.trans_le (min_le_right _ _)
  have h₃ := mul_pos (sub_pos.mpr hbc) hU
  have h₄ (r : Amp → Plane) : unitSq (r ∘ F) = unitSq (r ∘ oscillation k x) :=
    sum_congr rfl fun i _ => by rw [Function.comp_apply,hx _ (box_unit hN i)]; rfl
  rw [h₄,h₄,wave_unit] at h₃
  have h₅ : symbol m n ℓ N c F = symbol m n ℓ N c (oscillation k x) :=
    congrArg₂ (· + ·) (aug_eq hN fun v hv => congrArg re (hx v hv))
      (aug_eq hN fun v hv => congrArg im (hx v hv))
  rw [h₅,symbol_eq,wave_unit,wave_elastic,wave_wedge]
  linarith only [h₃,hB k (re x),hB k (im x)]

end LJ.Exp.Deformation.Gap
