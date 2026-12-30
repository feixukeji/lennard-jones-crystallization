import LJExp.Atlas.Replacement.Change

/-! # Comparing the means of the two work observables -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack potential prob centered Coupled)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {ν : Measure Ω'} {a b : ℝ}

lemma take_mean {f : Ω' → ℝ} {π : Ω → Ω'} (hp : MeasurePreserving π μ ν) (h : Mean ν f a) :
    Mean μ (fun x => f (π x)) a := by
  refine ⟨hp.integrable_comp_of_integrable h.int,le_trans (le_of_eq ?_) h.le⟩
  have hm : AEStronglyMeasurable f (μ.map π) := hp.map_eq.symm ▸ h.int.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]

lemma take_integral {f : Ω' → ℝ} {π : Ω → Ω'} (hp : MeasurePreserving π μ ν) (h : Integrable f ν) :
    (∫ x, f (π x) ∂μ) = ∫ x, f x ∂ν := by
  have hm : AEStronglyMeasurable f (μ.map π) := hp.map_eq.symm ▸ h.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]

lemma zero_pull {d : ℕ} {Q : Measure (Vec d)} [IsProbabilityMeasure Q]
    (hc : centered Q) (hQ : MemLp id 2 Q) {π : Ω → Vec d} (hp : MeasurePreserving π μ Q)
    (U : Vec d →L[ℝ] ℝ) : Pressure.ZeroMean μ (fun x => U (π x)) := by
  obtain ⟨hi,he⟩ := Euclidean.zero_test hc hQ U
  exact ⟨hp.integrable_comp_of_integrable hi,(take_integral hp hi).trans he⟩

variable {I : Type} {P K : I → Prop} {q n ℓ A B c t C D : ℝ} {W : Plane → Plane → ℝ}
  {L : Response} {y : I → Plane} (s : Stars P q y)

lemma work_mean (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Expansion W n ℓ A L) (hf : Forces W n ℓ B) (z : Flag I) (v : NZ)
    {f g : Ω → Plane} (mf : Measurable f) (mg : Measurable g)
    (h₁ : Mean μ (fun x => ‖f x‖^2) a) (h₂ : Mean μ (fun x => ‖g x‖^2) b) :
    Integrable (fun x => work s W ℓ L z v (f x) (g x)) μ ∧
      |∫ x, work s W ℓ L z v (f x) (g x) ∂μ| ≤ (10*A*ℓ+4*B)*Vibration.wt n v*(a+b) := by
  have hw := wt_pos n v
  have hi := (h₁.add h₂).mul (by positivity : 0 ≤ (10*A*ℓ+4*B)*Vibration.wt n v)
  let u := fun x => work s W ℓ L z v (f x) (g x)
  have hu : Measurable u := (work_cont s h hl hf z v).measurable.comp (mf.prodMk mg)
  have he (x) : ‖u x‖ ≤ (10*A*ℓ+4*B)*Vibration.wt n v*(‖f x‖^2+‖g x‖^2) := by
    rw [Real.norm_eq_abs]; exact work_size s hl ha hb h hf z v _ _
  have hi' := hi.int.mono' hu.aestronglyMeasurable (.of_forall he)
  exact ⟨hi',(norm_integral_le_integral_norm u).trans ((integral_mono hi'.norm hi.int he).trans hi.le)⟩

variable (z : Flag I) {S : Finset (Site × NZ)} {N M j d : ℕ} [NeZero M]
  {X : Site → Vec d →L[ℝ] Plane} {Q : Measure (Vec d)}
  {F : (Tor M → Plane) → ℝ} {π : Ω → Vec d} {ρ : Ω → Vec (dim (Tor M))}

def sample {d : ℕ} (X : Site → Vec d →L[ℝ] Plane) (x : Vec d) (i : Site) := X i x

def periodicMap (M : ℕ) [NeZero M] (i : Site) : Vec (dim (Tor M)) →L[ℝ] Plane :=
  (ev (offset M i)).comp (pack (Tor M)).symm.toContinuousLinearMap

def localMap (N j : ℕ) (X : Site → Vec d →L[ℝ] Plane) : Vec d →L[ℝ] (Tor N → Plane) :=
  ContinuousLinearMap.pi fun i => X (Pressure.folding j i)

lemma penalty_mean (K : I → Prop)
    (h : ∀ i, Mean Q (fun x => ‖X i x‖^2) D) (n ℓ : ℝ) (S : Finset (Site × NZ)) :
    Mean Q (fun x => penalty s z K n ℓ S (sample X x)) (bill s z K ℓ n S*(2*D)) := by
  have e (i : Site × NZ) : 0 ≤ Vibration.wt n i.2 * localCost s z K ℓ i :=
    mul_nonneg (wt_pos _ _).le (cost_nn ..)
  refine (Mean.sum S fun i => ((h i.1).add (h (i.1+i.2.1))).mul (e i)).mono (le_of_eq ?_)
  rw [bill,sum_mul,two_mul]

def gapField (X : Site → Vec d →L[ℝ] Plane) (π : Ω → Vec d)
    (ρ : Ω → Vec (dim (Tor M))) (x : Ω) :=
  sample X (π x) - sample (periodicMap M) (ρ x)

lemma folded_center [IsProbabilityMeasure Q] {Q' : Measure (Vec (dim (Tor M)))}
    [IsProbabilityMeasure Q'] (hc : centered Q) (hc' : centered Q')
    (hQ : MemLp id 2 Q) (hQ' : MemLp id 2 Q')
    (hπ : MeasurePreserving π μ Q) (hρ : MeasurePreserving ρ μ Q')
    (X : Site → Vec d →L[ℝ] Plane) (N j : ℕ) [NeZero N] (U : (Tor N → Plane) →L[ℝ] ℝ) :
    Pressure.ZeroMean μ (fun x => U (folded N j (gapField X π ρ x))) := by
  have e (x) : U (folded N j (gapField X π ρ x)) =
      U (localMap N j X (π x))-U (localMap N j (periodicMap M) (ρ x)) := (map_sub U _ _)
  simp_rw [e]
  exact (zero_pull hc hQ hπ (U.comp (localMap N j X))).sub
    (zero_pull hc' hQ' hρ (U.comp (localMap N j (periodicMap M))))

def gradPrice (n ℓ A B : ℝ) := 16+(A*(1+5*ℓ)+B)*weightSum n*16
def localPrice (n A B c C : ℝ) := (2*A+B)*(2*C)+16*B^2*(weightSum n/c)

set_option maxHeartbeats 600000 in
theorem patch_mean [IsProbabilityMeasure Q] (K : I → Prop) (hn : 2 < n) (hl : 0 < ℓ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : Expansion W n ℓ A L) (hf : Forces W n ℓ B)
    (hj : 1 ≤ j) (hM : 16*j ≤ M) (hS : inside M j S) (ht : 0 < t) (hc : 0 < c)
    (hk : Euclidean.SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x)
    (hF : Pinned.Moments (potential F t) b)
    (hQ : MemLp id 2 Q) (hz : centered Q) (hz' : centered (prob (potential F t)))
    (hπ : MeasurePreserving π μ Q) (hρ : MeasurePreserving ρ μ (prob (potential F t)))
    (hx : ∀ i, Mean Q (fun x => ‖X i x‖^2) (C*Pinned.H M))
    (hy : ∀ i, Mean (prob (potential F t)) (fun x => ‖periodicMap M i x‖^2) (C*Pinned.H M))
    (hG : Mean μ (fun x => Pressure.G (Gap.box j) (gapField X π ρ x)) D) :
    (∫ x, testWork s z W ℓ L S (sample (periodicMap M) x) ∂prob (potential F t)) -
      (∫ x, testWork s z W ℓ L S (sample X x) ∂Q) ≤
      gradPrice n ℓ A B * D + 4*C +
      localPrice n A B c C * Pinned.H M * bill s z K ℓ n S := by
  let N := 4*j
  let _ : NeZero N := ⟨by unfold N; omega⟩
  have p := Euclidean.gibbs hF
  have := p.1
  obtain ⟨U,Z,hZ,hU⟩ := angular_bound s z K hn (N := N) rfl hM hS ht hc hk hg hF hf hb
  have h₀ := folded_center hz hz' hQ (Euclidean.gibbs_second hk p) hπ hρ X N j U
  have h₁ := take_mean hπ (penalty_mean s z K hx n ℓ S)
  have h₂ := take_mean hρ hZ
  have h₃ := Pressure.mean_diff (f := fun x => X 0 (π x)) (g := fun x => periodicMap M 0 (ρ x))
    (take_mean hπ (hx 0)) (take_mean hρ (hy 0))
    ((X 0).continuous.measurable.comp hπ.measurable)
    ((periodicMap M 0).continuous.measurable.comp hρ.measurable)
  have hw := weightSum_nonneg n
  have hv : 0 < Pinned.H M := zero_lt_one.trans_le (Pinned.H_one _)
  have h₄ : Mean μ (fun x => -U (folded N j (gapField X π ρ x))) 0 :=
    ⟨h₀.1.neg,by rw [integral_neg,h₀.2,neg_zero]⟩
  have h₅ := ((((hG.mul (by unfold gradPrice; positivity : 0 ≤ gradPrice n ℓ A B)).add
    (h₃.mul (inv_pos.mpr hv).le)).add (h₁.mul (by positivity : 0 ≤ 2*A+B))).add h₂).add h₄
  have integr {d' : ℕ} {Q : Measure (Vec d')} (X : Site → Vec d' →L[ℝ] Plane)
      (hx : ∀ i, Mean Q (fun x => ‖X i x‖^2) (C*Pinned.H M)) :
      Integrable (fun x => testWork s z W ℓ L S (sample X x)) Q :=
    integrable_finsetSum _ fun i _ => (work_mean s hl ha hb h hf _ _
      (X i.1).continuous.measurable (X (i.1+i.2.1)).continuous.measurable
      (hx _) (hx _)).1
  have ix := integr X hx
  have iy := integr (periodicMap M) hy
  have ix' := hπ.integrable_comp_of_integrable ix
  have iy' := hρ.integrable_comp_of_integrable iy
  simp only [Function.comp_def] at ix' iy'
  rw [← take_integral hρ iy,← take_integral hπ ix,← integral_sub iy' ix']
  refine (integral_mono (iy'.sub' ix') h₅.int ?_).trans (h₅.le.trans_eq ?_)
  · intro x
    let Y := (pack (Tor M)).symm (ρ x)
    let R := gapField X π ρ x
    have e₁ := (abs_le.mp (hU (ρ x) R)).1
    have e₂ := (abs_le.mp (patch_change s z K hn hl ha hb h hf (N := N) rfl hS (sample X (π x)) Y)).1
    change testWork s z W ℓ L S (Pressure.periodic M Y) - testWork s z W ℓ L S (sample X (π x)) ≤
      gradPrice n ℓ A B * Pressure.G (Gap.box j) R + (Pinned.H M)⁻¹*‖R 0‖^2 +
        (2*A+B)*penalty s z K n ℓ S (sample X (π x)) + Z (ρ x) + -U (folded N j R)
    change -(16*Pressure.G (Gap.box j) R + (Pinned.H M)⁻¹*‖R 0‖^2 + Z (ρ x)) ≤
      angular s z W ℓ S Y R - U (folded N j R) at e₁
    change -(_ + _*(weightSum n*(16*Pressure.G (Gap.box j) R))) ≤
      _ - angular s z W ℓ S Y R at e₂
    unfold gradPrice
    linarith only [e₁,e₂]
  unfold localPrice
  field_simp; ring

end LJ.Exp.Atlas.Replacement
