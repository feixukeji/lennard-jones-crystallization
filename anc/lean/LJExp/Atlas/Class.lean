import LJExp.Atlas.Reference

/-! # The single-class integral at a finite auxiliary period

The signed terms left here are evaluated only on the intrinsic law
and the periodic reference. The physical field has been integrated out.
The same coefficient works for every class and particle count.
-/

open Finset Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Gap Pinned Comparison
open LJ.Exp.Euclidean (prob potential value)
open LJ.Exp.Vibration (mass mass_pos)
open Labels (Stars)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp R : ℝ} {χ : ℝ → ℝ}

def nontorus (d : Box) (χ : ℝ → ℝ) (κ : ℝ) (L : Response) (j : ℕ) [NeZero j]
    {Y : Fin M → Plane} {P : Fin M → Prop} {q : ℝ} (s : Stars P q Y)
    {J : Type} [Fintype J] (T : (J → Plane) →L[ℝ] (Fin M → Plane)) :=
  let F := model d.m d.n χ κ d.β d.ℓ j s T
  let u := mass j/2
  let W := Wz d.m d.n χ κ d.β
  (value F u - Fintype.card J * Vibration.free d.m d.n χ κ d.β d.ℓ j) +
    (-(∫ x, first s W d.ℓ L j (pulled T x) ∂prob (potential F u)) -
      prediction s d.m d.n χ κ d.β d.ℓ L j)

lemma logScale_le {r : ℝ} (hr : 0 ≤ r) (hj : r ≤ j) [NeZero j] :
    logScale r ≤ (128*overlap*(1+Real.log 201))*H j := by
  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast NeZero.one_le
  have hj₀ := zero_lt_one.trans_le hj₁
  have hh := Real.log_le_log (by positivity : 0 < 1+200*r)
    (show 1+200*r ≤ 201*j by linarith)
  rw [Real.log_mul (by norm_num) hj₀.ne'] at hh
  rw [logScale,mul_assoc (128*overlap),H]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) overlap_nonneg)
  linarith only [hh,mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 201)) (Real.log_nonneg hj₁)]

def logFactor := 128*overlap*(1+Real.log 201)

lemma logFactor_pos : 0 < logFactor := by
  have := logScale_pos (d := 0) le_rfl
  have hh : 0 < 128*overlap := by simpa [logScale] using this
  exact mul_pos hh (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 201)])

private lemma collect {x v g w p a σ S k D H r C J b l t : ℝ}
    (hv : x ≤ g + variance b r*t*l)
    (hg : g ≤ v - w + C*k*r) (hp : p ≤ σ*a+J*S*H)
    (hr : r ≤ logFactor*H) (hr₀ : 0 ≤ r)
    (hk : k ≤ 2*S) (hS : 0 ≤ S) (hC : 0 < C) (hb : 0 < b)
    (ht : 0 ≤ t) (hl : 0 ≤ l) :
    x ≤ D + σ*a + ((J+2*C*logFactor)*S + variance b logFactor*t*l)*H +
      ((v-D)+(-w-p)) := by
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC.le) hr₀).trans
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ C*(2*S) by positivity))
  have h₂ : variance b r ≤ variance b logFactor*H := by
    unfold variance
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
        hb.le) (by positivity)) (le_of_eq (by ring))
  linarith only [hv,hg,hp,h₁,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ ht) hl]

set_option maxHeartbeats 1300000 in
theorem class_bound (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∃ R q₀ C A B : ℝ, 10 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      0 < C ∧ 0 < A ∧ 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ [NeZero j]
      {β t : ℝ}, 0 < β → t ∈ Ioo 1 tp →
      let ℓ := ell m n t
      let W := Wz m n χ κ β
      ∃ σ ∈ Icc 0 C, ∃ L : Response, Expansion W n ℓ A L ∧ Forces W n ℓ B ∧
      ∀ p : Geometry, R ≤ p.r → p.q ≤ q₀ →
      ∀ {S r : ℝ}, 1 ≤ S → R ≤ 3*(r+4) → 3*(r+4) ≤ p.r →
      20*(4*S/ℓ) ≤ j →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t S
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
      (∃ i, anchors e i) →
      ∀ s : Stars (far (anchors e) (coordinates e) r) p.q (coordinates e),
      let T := f.retained (Subtype.val ∘ e)
      ∃ b, f.keptTilt d p χ κ (Subtype.val ∘ e) b ≤
        ee (f.l*Vibration.free m n χ κ β ℓ j + σ*(keptArea f d p z-f.l) +
          C*(strainCost f d p + (mass j/2)*f.l)*H j + nontorus d χ κ L j s T) := by
  obtain ⟨k₁,hk₁,h₁⟩ := compare_uniform hn hm hχ htp
  obtain ⟨k₂,a,hk₂,ha,h₂⟩ := mass_remove hn hm hχ htp
  obtain ⟨k₃,b,c,hk₃,hb,hc,h₃⟩ := reference_laws hn hm hχ htp
  refine ⟨min k₁ (min k₂ k₃),by positivity,?_⟩
  intro κ hκ hκ'
  simp only [le_min_iff] at hκ'
  obtain ⟨R₁,q₁,C,A,B,hR₁,hq₁,hq₁',hC,hA,hB,h₄⟩ := h₁ κ hκ hκ'.1
  obtain ⟨R₂,q₂,hR₂,hq₂,_,h₅⟩ := h₂ κ hκ hκ'.2.1
  let J := referenceCost A B (Gen.spacing m n) n b c
  have hJ : 0 < J := reference_cost_pos hA hB hb hc (Gen.spacing_pos hn hm) n
  have hlog := logFactor_pos
  have hv := variance_pos ha hlog
  let U := max c (max (J+2*C*logFactor) (variance a logFactor))
  have hU : 0 < U := hc.trans_le (le_max_left _ _)
  refine ⟨max (3*(R₁+4)) R₂,min q₁ q₂,U,A,B,hR₂.trans (le_max_right _ _),
    lt_min hq₁ hq₂,(min_le_left _ _).trans hq₁',hU,hA,hB,?_⟩
  filter_upwards [h₃,h₄] with j h₆ h₇
  intro inst β t hβ ht ℓ W
  have ht' : t ∈ Icc 1 tp := Ioo_subset_Icc_self ht
  obtain ⟨L,hx,hf,h₈⟩ := h₇ hβ ht'
  obtain ⟨hmo,hi,hs⟩ := h₆ hκ hκ'.2.2 hβ ht'
  let σ := pressure m n χ κ β ℓ j / 2
  refine ⟨σ,⟨div_nonneg hs.1 (by norm_num),(half_le_self hs.1).trans (hs.2.trans (le_max_left _ _))⟩,
    L,hx,hf,?_⟩
  intro p hpr hpq S r hS hr hr' hj N M f z d h hz e hpin s T
  have hq : 0 < p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
  have hr₁ : R₁ ≤ r := by linarith only [(max_le_iff.mp hr).1]
  have reg := canonical_regime hn hm hβ ht.1 hS
  have hl : 0 < ℓ := reg.spacing
  have hd : 0 ≤ 4*S/ℓ := by positivity
  let y := coordinates e
  let K := anchors e
  let Y := f.Y d p ∘ (Subtype.val ∘ e)
  have hclean : clean K y p.q r :=
    (show clean K y p.q (p.r/3) from clean_at_mean h hz e).mono le_rfl (by linarith)
  have hu := half_pos (mass_pos j)
  have hg := h₈ (Y := Y) (K := K) hq (le_min_iff.mp hpq).1 hr₁ hd hu
    (kept_separation h hz e) hclean (kept_length reg h e) hj hpin s
    (retainedIndex hz e) T (free_range hz e) (retained_free hz e) (locked e)
  obtain ⟨v,hv'⟩ := h₅ p (max_le_iff.mp hpr).2 (le_min_iff.mp hpq).2 hβ ht hS hu h hz e s
  have he := signed_stress reg h hz e s (free_active (by linarith)) hA.le hB.le hb.le hc.le
    hx hf hmo hi hs
  have hS₀ : 0 ≤ strainCost f d p := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  have h₉ : (Labels.kCount K:ℝ) + Labels.strain p.q y ≤ 2*strainCost f d p :=
    (add_le_add (Nat.cast_le.mpr (counts hz e).1) le_rfl).trans (kept_strain h hz e)
  have hj' : 4*S/ℓ ≤ j := by linarith
  refine ⟨v,hv'.trans (ee_mono ?_)⟩
  have hh := collect (D := f.l*Vibration.free m n χ κ β ℓ j)
    (x := value (actual m n χ κ β Y s T) (mass j/2) +
      variance a (logScale (4*S/ℓ))*(mass j/2)*f.l) le_rfl hg he (logScale_le hd hj')
    (logScale_pos hd).le h₉ hS₀ hC ha hu.le (Nat.cast_nonneg _)
  refine hh.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (zero_le_one.trans (H_one j)))) le_rfl)
  rw [mul_add U]
  have h₁₀ : max (J+2*C*logFactor) (variance a logFactor) ≤ U := le_max_right _ _
  exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₁₀) hS₀)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₁₀)
      hu.le) (Nat.cast_nonneg _)).trans_eq (mul_assoc ..))

end LJ.Exp.Atlas
