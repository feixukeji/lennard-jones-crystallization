import LJExp.Deformation.Gap.Kernel

/-! # Uniform penalty for incompatible amplitudes -/

open Filter Topology Finset
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu cross)

variable {m n ℓ c : ℝ} {N : ℕ}

def defect (k : Wave) (F : Site → Amp) (v w : Site) :=
  F (v+w) - (F v + phase k v • F w)

def penalty (N : ℕ) (k : Wave) (F : Site → Amp) :=
  ∑ v ∈ box N, ∑ w ∈ box N, if v+w ∈ box N then
    ∑ a, Complex.normSq (defect k F v w a) else 0

lemma penalty_nn (N : ℕ) (k : Wave) (F : Site → Amp) : 0 ≤ penalty N k F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · exact le_rfl

lemma compatible_of_zero {k : Wave} {F : Site → Amp} (h : penalty N k F = 0) :
    Compatible N k F := by
  have hn (v w : Site) : 0 ≤ if v+w ∈ box N then
      ∑ a, Complex.normSq (defect k F v w a) else 0 := by
    split
    · exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · exact le_rfl
  intro v hv w hw hvw
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun v _ => sum_nonneg fun w _ => hn v w)).mp h v hv
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun w _ => hn v w)).mp h₁ w hw
  rw [ite_eq_left hvw] at h₂
  have h₃ : defect k F v w = 0 := funext fun a => Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h₂ a (mem_univ _))
  exact sub_eq_zero.mp h₃

abbrev Data (N : ℕ) := ↥(box N) → Amp
def read (F : Data N) (v : Site) := if h : v ∈ box N then F ⟨v,h⟩ else 0

@[fun_prop] lemma continuous_read (v : Site) : Continuous (fun F : Data N => read F v) := by
  unfold read
  split <;> fun_prop

@[fun_prop] lemma continuous_re : Continuous re := by
  unfold re; fun_prop

@[fun_prop] lemma continuous_im : Continuous im := by
  unfold im; fun_prop

lemma continuous_aug (m n ℓ c : ℝ) (r : Amp → Plane) (hr : Continuous r) :
    Continuous (fun F : Data N => augmented m n ℓ N c (r ∘ read F)) := by
  simp only [augmented,elastic,unitSq,wedge,Q,bf_eq,cross,Function.comp_apply]
  fun_prop

lemma continuous_pen (N : ℕ) :
    Continuous (fun x : Wave × Data N => penalty N x.1 (read x.2)) := by
  unfold penalty
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun w _ => ?_
  split
  · refine continuous_finsetSum _ fun a _ => ?_
    simp only [defect,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,phase,
      Complex.normSq_apply]
    fun_prop
  · exact continuous_const

private lemma compact_penalty {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ x ∈ s, g x = 0 → 0 < f x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ s, 0 ≤ f x + K * g x := by
  let P := fun A : Set X => ∃ K : ℝ, 0 < K ∧ ∀ x ∈ A, 0 ≤ f x + K * g x
  refine hs.induction_on (p := P) ⟨1,one_pos,fun _ he => False.elim he⟩ ?_ ?_ ?_
  · rintro A B hab ⟨K,hK,hb⟩
    exact ⟨K,hK,fun x hx => hb _ (hab hx)⟩
  · rintro A B ⟨K,hK,ha⟩ ⟨L,hL,hb⟩
    refine ⟨K+L,by positivity,fun x hx => ?_⟩
    rcases hx with hx|hx
    · linarith only [ha x hx,mul_nonneg hL.le (hn x)]
    · linarith only [hb x hx,mul_nonneg hK.le (hn x)]
  intro x hx
  obtain ⟨K,hK,hx'⟩ : ∃ K : ℝ, 0 < K ∧ 0 < f x + K * g x := by
    rcases (hn x).eq_or_lt with he|he
    · exact ⟨1,one_pos,by rw [← he,mul_zero,add_zero]; exact h x hx he.symm⟩
    exact ⟨(|f x|+1)/g x,by positivity,by
      rw [div_mul_cancel₀ _ he.ne']; linarith [neg_le_abs (f x)]⟩
  have he : ∀ᶠ y in 𝓝 x, 0 < f y + K * g y :=
    (hf.add (hg.const_mul _)).continuousAt.eventually (lt_mem_nhds hx')
  exact ⟨_,mem_nhdsWithin_of_mem_nhds he,K,hK,fun _ hy => hy.le⟩

lemma aug_smul (m n ℓ c t : ℝ) (N : ℕ) (f : Site → Plane) :
    augmented m n ℓ N c (t • f) = t^2 * augmented m n ℓ N c f := by
  have hc (x y : Plane) : cross (t • x) (t • y) = t^2 * cross x y := by
    simp only [cross,PiLp.smul_apply,smul_eq_mul]; ring
  simp only [augmented,elastic,Q,unitSq,wedge,Pi.smul_apply,bf_smul,hc,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,← mul_sum]
  ring

lemma symbol_smul (m n ℓ c t : ℝ) (N : ℕ) (F : Site → Amp) :
    symbol m n ℓ N c (t • F) = t^2 * symbol m n ℓ N c F := by
  have h₁ : re ∘ (t • F) = t • (re ∘ F) := by
    funext v; ext a; simp [re]
  have h₂ : im ∘ (t • F) = t • (im ∘ F) := by
    funext v; ext a; simp [im]
  rw [symbol,h₁,h₂,aug_smul,aug_smul,← mul_add]; rfl

lemma penalty_smul (N : ℕ) (k : Wave) (t : ℝ) (F : Site → Amp) :
    penalty N k (t • F) = t^2 * penalty N k F := by
  have h (v w : Site) : defect k (t • F) v w = t • defect k F v w := by
    simp only [defect,Pi.smul_apply,smul_add,smul_sub,smul_comm (phase k v) t]
  simp only [penalty,mul_sum,mul_ite,mul_zero,h,Pi.smul_apply]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  split
  · refine sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      Complex.normSq_eq_norm_sq]
  · rfl

def cell := Set.Icc ((-Real.pi,-Real.pi) : Wave) (Real.pi,Real.pi)

theorem edge_symbol (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℝ, 0 < K ∧
      ∀ k ∈ cell, ∀ F : Data N,
        0 ≤ symbol m n ℓ N c (read F) + K * penalty N k (read F) := by
  obtain ⟨c,hc,h⟩ := kernel_positive hn hm hl ha
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  let f := fun x : Wave × Data N => symbol m n ℓ N c (read x.2)
  let g := fun x : Wave × Data N => penalty N x.1 (read x.2)
  have hf : Continuous f := ((continuous_aug m n ℓ c re continuous_re).add
    (continuous_aug m n ℓ c im continuous_im)).comp continuous_snd
  have hs : IsCompact (cell ×ˢ Metric.sphere (0 : Data N) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hp : ∀ x ∈ cell ×ˢ Metric.sphere (0 : Data N) 1, g x = 0 → 0 < f x := by
    rintro ⟨k,F⟩ ⟨-,hF⟩ he
    apply hN k _ (compatible_of_zero he)
    by_contra! hz
    have hzero : F = 0 := funext fun v => by simpa [read,v.2] using hz v.1 v.2
    simp [hzero] at hF
  obtain ⟨K,hK,hb⟩ := compact_penalty hs hf (continuous_pen N) (fun _ => penalty_nn _ _ _) hp
  refine ⟨K,hK,fun k hk F => ?_⟩
  by_cases h₀ : F = 0
  · have hr : read F = 0 := by funext v; simp [h₀,read]
    have hz := symbol_smul m n ℓ c 0 N (read F)
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
    rw [hr,hz,zero_add]
    exact mul_nonneg hK.le (penalty_nn _ _ _)
  have hf' := norm_pos_iff.mpr h₀
  let t := ‖F‖⁻¹
  have ht : t • F ∈ Metric.sphere (0 : Data N) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by unfold t; positivity)]
    exact inv_mul_cancel₀ hf'.ne'
  have he := hb (k,t • F) ⟨hk,ht⟩
  have hr : read (t • F) = t • read F := by
    funext v
    by_cases hv : v ∈ box N <;> simp [read,hv]
  dsimp only [f,g] at he
  rw [hr,symbol_smul,penalty_smul,mul_left_comm K,← mul_add] at he
  exact nonneg_of_mul_nonneg_right he (by unfold t; positivity)

end LJ.Exp.Deformation.Gap
