import LJExp.Comparison.Balance

/-!
# A canonical comparison for the low-energy part of the square

Only crystals satisfying `N = r_s (L+collar)²` are required. There is no
chemical potential in the canonical estimate. The constant chemical
potential term for each particle count is restored before summing.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.LowStatement

variable {m n L θ R ε β t s A γ U μ : ℝ} {N : ℕ}

def squareTerm (L : ℝ) (F : (Fin N → Plane) → ℝ≥0∞) :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : Fin N → Plane | ∀ i, x i ∈ Local.square 0 L}, F x

lemma squareTerm_mono {F G : (Fin N → Plane) → ℝ≥0∞}
    (h : ∀ x, Function.Injective x → (∀ i, x i ∈ squareBox L) → F x ≤ G x) :
    squareTerm L F ≤ squareTerm L G := by
  unfold squareTerm
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  rw [ae_restrict_iff' (Low.measurableSet_pi (measurableSet_square 0 L))]
  filter_upwards [Local.ae_injective N] with x hi hx
  refine h x hi fun i j => ?_
  have h₁ := hx i j
  simp only [PiLp.zero_apply, zero_add] at h₁
  exact ⟨h₁.1, h₁.2.le⟩

lemma unoccupied {A : ℝ} (ha : 0 < A) (he : scaleError n β L ≤ 2 * L^2)
    (h : ¬ Occupied m n β t L (2*A) N) :
    squareTerm L (lowWeight m n β t R ε θ L A N) = 0 := by
  refine le_zero_iff.mp ((squareTerm_mono (G := fun _ => 0) ?_).trans_eq ?_)
  · intro x hi hx
    have hh : ¬ β * cost m n t L x ≤ A * scaleError n β L :=
      fun hc => h ⟨x,hi,hx,hc.trans ((mul_le_mul_of_nonneg_left he ha.le).trans_eq (by ring))⟩
    rw [lowWeight, ite_eq_right hh]
  · simp [squareTerm]

lemma canonical_term {θ' ε' : ℝ} (hb : 0 < β) (hθ : 0 < θ) (hθ' : θ ≤ θ')
    (htr : ∀ {S : Config} {x : Plane}, DefectAt m n (ell m n t) R ε S x →
      DefectAt m n (ell m n s) (2*R) ε' S x) :
    squareTerm L (lowWeight m n β t R ε θ L A N) ≤
      ENNReal.ofReal (Real.exp (β * muT m n t * N)) *
      squareTerm L (rewardWeight m n β 0 (ell m n s) (2*R) ε' θ' L N) := by
  let F := rewardWeight m n β 0 (ell m n s) (2*R) ε' θ' L N
  let c := ENNReal.ofReal (Real.exp (β * muT m n t * N))
  have he : squareTerm L (fun x => c * F x) = c * squareTerm L F := by
    rw [squareTerm, lintegral_const_mul' _ _ (show c ≠ ⊤ from ENNReal.ofReal_ne_top),
      squareTerm, mul_left_comm]
  refine (squareTerm_mono ?_).trans_eq he
  intro x _ _
  rw [lowWeight]
  split
  · have h₁ : defectCount m n (ell m n t) R ε (Local.square 0 L) (cf x) ≤
        defectCount m n (ell m n s) (2*R) ε' (Local.square 0 L) (cf x) :=
      measure_mono fun _ hx => ⟨hx.1,htr hx.2⟩
    have h₂ := ENNReal.toReal_mono (defectCount_ne_top _ (Subset.refl _)) h₁
    have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hθ' hb.le) h₂ ENNReal.toReal_nonneg
      (mul_pos hb (hθ.trans_le hθ')).le
    unfold F c rewardWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h₃]))
  · exact zero_le

lemma canonical_from_slices (hn : 2 < n) (hm : n < m) (hL : 0 < L)
    (hs : L^3 ≤ Real.exp γ)
    (h : Slices (rewardWeight m n β 0 (ell m n s) R ε θ L N) L γ U) :
    squareTerm L (rewardWeight m n β 0 (ell m n s) R ε θ L N) ≤
      ENNReal.ofReal (Real.exp (U + N/L)) := by
  have hperm (σ : Equiv.Perm (Fin N)) (x : Fin N → Plane) :
      rewardWeight m n β 0 (ell m n s) R ε θ L N (reorder σ x) =
      rewardWeight m n β 0 (ell m n s) R ε θ L N x := by
    rw [rewardWeight, rewardWeight, energy_perm hn hm, show cf (reorder σ x) = cf x from cf_comp x σ]
  have hg := sum_fixed_exp (U := U + 2*N/L) hperm hL hs (by rw [add_sub_cancel_right]; exact h)
  refine hg.trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 2; ring

def siteFree (m n : ℝ) (χ : ℝ → ℝ) (κ β s : ℝ) :=
  fBeta m n χ κ β (ell m n s) - Real.log β - β * eT m n s

def MatchedUpper : Prop :=
  ∀ m n : ℝ, 2 < n → n < m → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ tp : ℝ, 1 < tp →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ α c C θ b : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧ 0 < b ∧
      ∀ β : ℝ, b ≤ β → ∃ L : ℝ, Scale α β L ∧
      ∀ (N : ℕ) (s : ℝ), s ∈ Ioo 1 tp → rT m n s = densityBox m n L N →
        squareTerm L (rewardWeight m n β 0 (ell m n s) R ε θ L N) ≤
          ENNReal.ofReal (Real.exp (N * siteFree m n χ κ β s +
            C * β * L^2 * Real.exp (-c * β)))

lemma sum_squareTerms (hL : 0 < L) {G : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞}
    (h : ∀ N, squareTerm L (G N) ≤ ENNReal.ofReal (Real.exp (U - N/L))) :
    poissonInt (Local.square 0 L) G ≤ ENNReal.ofReal (Real.exp (U + L - L^2)) := by
  rw [poissonInt, volume_square 0 hL.le, ENNReal.toReal_ofReal (sq_nonneg _),
    sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum ?_).trans (geom_le hL)) _
  intro N
  rw [show (univ.pi fun _ : Fin N => Local.square 0 L) =
    {x : Fin N → Plane | ∀ i, x i ∈ Local.square 0 L} by ext; simp]
  refine (h N).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 2; ring

lemma padded_upper {χ : ℝ → ℝ} {κ η tp P : ℝ} (hL : 1 ≤ L) (hb : 1 ≤ β)
    (hn : 2 < n) (hm : n < m) (he : 0 < η) (hs : s ∈ Ioo 1 tp)
    (hN : rT m n s = densityBox m n L N)
    (hx : ∃ t ∈ Icc (1-η) tp, IsMaxOn (refBranch m n χ κ β μ) (Icc (1-η) tp) t)
    (hp : pRef m n χ κ η tp β μ ≤ P) (hP : 0 < P) :
    β * μ * N + N * siteFree m n χ κ β s + N/L ≤
      β * pRef m n χ κ η tp β μ * L^2 +
      (P * (2 * collar m n + collar m n ^ 2) + rT m n tp * (1+collar m n)^2) * β * L := by
  have hb' := zero_lt_one.trans_le hb
  have hl := zero_lt_one.trans_le hL
  have hd := collar_pos m n
  have hr := rT_pos hn hm (show 0 < tp by linarith [hs.1,hs.2])
  have h₁ := matched_bulk (χ := χ) (κ := κ) (μ := μ) hl.le hb' hN
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ref_le he hs hx) hb'.le)
    (area_pos hl.le m n).le
  have h₃ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ β * (2 * collar m n * L + collar m n ^ 2) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hL (show 0 ≤ P * β * collar m n ^ 2 by positivity)
  have h₅ : (N : ℝ)/L ≤ rT m n tp * (1+collar m n)^2 * β * L := by
    rw [div_le_iff₀ hl]
    refine (matched_number hn hm hL hs hN).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hb
      (show 0 ≤ rT m n tp * (1+collar m n)^2 * L^2 by positivity)]
  unfold area at h₁ h₂
  unfold siteFree
  linarith only [h₁,h₂,h₃,h₄,h₅]

end LJ.Exp.Comparison
