import LJExp.Finite.Exact.Trial
import LJExp.Comparison.OccupiedArea
import LJExp.Finite.Reward

/-!
# Area and free energy in an unmatched square

The remaining quantity is an explicit ratio of centred vibrational
integrals. Its numerator uses only the retained particles. The pressure,
chemical potential, factorials, code and reward do not enter this ratio.
The signed area coefficient matters at unmatched particle counts.
-/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open LJ.Exp.Comparison (keptArea strainCost)
open Pinned (ee ee_mono)

variable {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {χ : ℝ → ℝ}
  {m n β t tp κ σ J B α L : ℝ}

def allowance (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ B J σ : ℝ)
    (c : Fiber N) (z : c.Space) :=
  c.l * fBeta d.m d.n χ κ d.β d.ℓ + σ * (keptArea c d p z - c.l) +
    J * Real.log (2*B) * strainCost c d p

def vibrationRatio (d : Box) (p : Geometry) (χ : ℝ → ℝ) (κ B J σ : ℝ) : ℝ≥0∞ :=
  max 1 (⨆ (N : ℕ) (c : Fiber N) (_ : c.Facts d p) (z : c.Space) (_ : z ∈ c.sites d p)
    (M : ℕ) (e : Fin M ≃ c.Survivors d p z),
      (⨅ b, c.keptTilt d p χ κ (Subtype.val ∘ e) b) * ee (-allowance d p χ κ B J σ c z))

lemma log_ratio (f : c.Facts d p) (z : c.Space) (hz : z ∈ c.sites d p)
    {M : ℕ} (e : Fin M ≃ c.Survivors d p z)
    (hr : vibrationRatio d p χ κ B J σ ≠ ⊤) (η : ℝ) (he : 0 < η) :
    ∃ b, c.keptTilt d p χ κ (Subtype.val ∘ e) b ≤
      ee (allowance d p χ κ B J σ c z + Real.log (vibrationRatio d p χ κ B J σ).toReal + η) := by
  let R := vibrationRatio d p χ κ B J σ
  let X := allowance d p χ κ B J σ c z
  let G := c.keptTilt d p χ κ (Subtype.val ∘ e)
  have h₁ : (⨅ b, G b) * ee (-X) ≤ R := by
    apply le_trans _ (le_max_right _ _)
    exact le_iSup_of_le N (le_iSup_of_le c (le_iSup_of_le f (le_iSup_of_le z
      (le_iSup_of_le hz (le_iSup_of_le M (le_iSup_of_le e le_rfl))))))
  have hR : 1 ≤ R := le_max_left _ _
  have hp : 0 < R.toReal := ENNReal.toReal_pos (one_pos.trans_le hR).ne' hr
  have h₂ : (⨅ b, G b) ≤ ee (X+Real.log R.toReal) := by
    apply (ENNReal.mul_le_mul_iff_left
      (show ee (-X) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      ENNReal.ofReal_ne_top).mp
    rw [← ee_add,add_right_comm,add_neg_cancel,zero_add,ee,ee,
      Real.exp_log hp,ENNReal.ofReal_toReal hr]
    exact h₁
  have h₃ : (⨅ b, G b) < ee (X+Real.log R.toReal+η) := h₂.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith)))
  obtain ⟨b,hb⟩ := iInf_lt_iff.mp h₃
  exact ⟨b,hb.le⟩

lemma area_upper (h : Regime d) (f : c.Facts d p) {z : c.Space} (hz : z ∈ c.sites d p) :
    keptArea c d p z ≤ rT d.m d.n d.t * (d.L + Comparison.collar d.m d.n)^2 := by
  have hL := zero_le_one.trans h.side
  have hY : Labels.Square 1 d.L (c.Y d p) := by
    refine ⟨WithLp.toLp 2 (fun _ => d.L/2), LinearIsometryEquiv.refl ℝ Plane,?_⟩
    intro i j
    change |c.Y d p i j - d.L/2| ≤ 1*d.L/2
    rw [abs_le]
    constructor <;> linarith [(f.square i j).1,(f.square i j).2]
  have hk : fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) :=
    Labels.Labelled.border_eq hz.2
  obtain ⟨_,_,_,hA,_⟩ := Faces.trimmed_comparison p.ok (f.atMean hz) h.spacing hk hL hY
  exact hA.trans (mul_le_mul_of_nonneg_left (Comparison.area_lower hL _ _)
    (rT_pos h.hn h.hm (zero_lt_one.trans h.ht)).le)

def failures (ℓ τ : ℝ) {N : ℕ} (x : Fin N → Plane) :=
  hexCount τ (Gen.resc ℓ x) id

lemma failures_perm (ℓ τ : ℝ) (e : Equiv.Perm (Fin N)) (x : Fin N → Plane) :
    failures ℓ τ (Comparison.reorder e x) = failures ℓ τ x := by
  have he : {i // ¬ Local.Hexagonal τ (Gen.resc ℓ (Comparison.reorder e x)) i} ≃
      {i // ¬ Local.Hexagonal τ (Gen.resc ℓ x) i} :=
    e.subtypeEquiv (fun i => not_congr (Labels.hex_perm (x := Gen.resc ℓ x) e i))
  exact congrArg Nat.cast (Nat.card_congr he)

lemma failures_le {z : c.Space} (hz : z ∈ c.sites d p) :
    failures d.ℓ p.τ (c.X z) ≤ c.k := by
  let y := Gen.resc d.ℓ (c.X z)
  have h₁ : ∀ i, ¬Local.Hexagonal p.τ y i → fixed c.s i := by
    intro i hi
    rw [Labels.Labelled.border_eq hz.2]
    exact ⟨i,hi,by rw [sub_self,norm_zero]; exact mul_nonneg (by linarith [p.ok.radius]) aLJ_pos.le⟩
  let g := fun i : {i // ¬Local.Hexagonal p.τ y i} => (⟨i.1,h₁ _ i.2⟩ : c.s)
  have h₂ := Nat.card_le_card_of_injective g fun i j h =>
    Subtype.ext (congrArg (fun x : c.s => x.val) h)
  rw [Nat.card_eq_fintype_card (α := c.s),Fintype.card_coe] at h₂
  exact Nat.cast_le.mpr h₂

lemma charge_all (hn : 2 < n) (hm : n < m) (p : Geometry) :
    ∃ H : ℝ, 0 < H ∧ ∀ {β t L : ℝ}, 1 < t → 1 ≤ L → ∀ {N : ℕ} {c : Fiber N},
      let d := canonical m n β t L
      c.Facts d p → strainCost c d p + c.k ≤ H * Comparison.cost m n t L (c.Y d p) := by
  obtain ⟨A,hA,h⟩ := Comparison.charge_uniform hn hm
  have hp := p.positive
  have hD : 0 < Labels.borderConst p.r := by unfold Labels.borderConst; positivity
  refine ⟨2*Labels.borderConst p.r*(A/p.τ^2)+A,by positivity,?_⟩
  intro β t L ht hL N c d f
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero f.positive
  obtain ⟨-,h₁,h₂⟩ := h (zero_le_one.trans hL) ht f.injective f.square
  have h₃ := h₂ _ hp p.ok.tau
  have h₄ : (Labels.failures p.τ (Gen.resc d.ℓ (c.Y d p)):ℝ) ≤
      A/p.τ^2 * Comparison.cost m n t L (c.Y d p) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm]; exact h₃
  have h₅ := (f.atMean hz).charge.trans (mul_le_mul_of_nonneg_left h₄ hD.le)
  rw [k_eq] at h₅
  unfold strainCost Fiber.k
  have h₆ : Labels.strain p.q (Gen.resc d.ℓ (c.Y d p)) ≤
      A * Comparison.cost m n t L (c.Y d p) := h₁ _ p.ok.test
  linarith only [h₅,h₆]

def bulk (m n : ℝ) (χ : ℝ → ℝ) (κ β t L σ : ℝ) (N : ℕ) :=
  N * Comparison.siteFree m n χ κ β t +
    (β * gT m n t + σ) * (rT m n t * (L + Comparison.collar m n)^2 - N)

private lemma accounting {k l S w E Z g e f A X R : ℝ}
    (hb : 0 < β) (hk : 0 ≤ k) (he : 0 ≤ E) (hkS : k ≤ S)
    (hl : 0 ≤ Real.log (2*B)) (hf : Real.log β - f + σ ≤ 2*Real.log (2*B))
    (hN : k+l=N)
    (hz : Z ≤ l*f + σ*(X-l) + J*Real.log (2*B)*S + R +
      β*(E/4-(E+(e+g)*N-A*g)) - l*Real.log β)
    (hw : Real.log 2*w + 3*α*β*k + α*β*k + (J+2)*Real.log (2*B)*S ≤ β*E/2) :
    Z + α*β*k + w*Real.log 2 + 3*α*β*k ≤
      N*(f-Real.log β-β*e)+(β*g+σ)*(A-N)+R+σ*(X-A) := by
  linarith only [hz,hw,mul_le_mul_of_nonneg_right hf hk,
    mul_le_mul_of_nonneg_left hkS hl,mul_nonneg hb.le he,
    congrArg (fun y => y*(f-Real.log β-σ)) hN]

lemma fiber_log (hn : 2 < n) (hm : n < m) (hb : 0 < β) (ht : t ∈ Ioo 1 tp) (hL : 1 ≤ L)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hr : p.δ/(1-p.δ) ≤ κ)
    (hf : Real.log β - fBeta m n χ κ β (ell m n t) + σ ≤ 2*Real.log (2*B))
    (ha : 0 < α) (hLB : L ≤ B) (hB : B ≤ Real.exp (α*β)) (hlog : Real.log 2 ≤ α*β)
    {H : ℝ} (hJ : 0 < J) (hH : 0 < H)
    (hsmall : (2*coefficient m n tp p.δ*Real.log 2+3+2*(J+2)+1)*α*H ≤ 1/2)
    (f : c.Facts (canonical m n β t L) p)
    (hcost : strainCost c (canonical m n β t L) p + c.k ≤
      H * Comparison.cost m n t L (c.Y (canonical m n β t L) p))
    (hrem : c.Budget (canonical m n β t L) p)
    (hfin : vibrationRatio (canonical m n β t L) p χ κ B J σ ≠ ⊤) :
    let d := canonical m n β t L
    ∀ z ∈ c.sites d p,
    Real.log (c.Z d p) + α*β*c.k + price c.w.val + 3*α*β*c.k ≤
      bulk m n χ κ β t L σ N + Real.log (vibrationRatio d p χ κ B J σ).toReal +
      σ * (keptArea c d p z - rT m n t * (L + Comparison.collar m n)^2) := by
  intro d z hz
  have h := canonical_regime hn hm hb ht.1 hL
  let e := (Fintype.equivFin (c.Survivors d p z)).symm
  have hz' := f.kept_log h hχ hk hr hrem hz e (log_ratio f z hz e hfin)
  have hE := Comparison.static_nonneg hn hm ht.1 (zero_le_one.trans hL) f.injective f.square
  have heq : Gen.energy m n (c.Y d p) = Comparison.cost m n t L (c.Y d p) +
      (eT m n t + gT m n t)*N - rT m n t * (L+Comparison.collar m n)^2*gT m n t := by
    unfold Comparison.cost muT pT; ring
  have hS := Labels.strain_nonneg p.q (Gen.resc d.ℓ (c.Y d p))
  have hlen := (f.uniform_length h ht.2.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hLB
      (by norm_num : (0:ℝ) ≤ 2))) (coefficient_pos _ _ _ _).le) (add_nonneg (Nat.cast_nonneg _) hS))
  have hw := Comparison.absorb_code (Nat.cast_nonneg c.k) hS (Nat.cast_nonneg c.k) hH
    (coefficient_pos m n tp p.δ) (show 0 ≤ J+2 by positivity) ha hb hB (hL.trans hLB)
    hlog hsmall hlen hcost
  have hN : (c.k:ℝ) + c.l = N := by exact_mod_cast c.counts
  simp only [allowance,canonical,Box.ℓ] at hz'
  simp only [d,canonical] at heq
  rw [heq] at hz'
  exact accounting hb (Nat.cast_nonneg c.k) hE (le_add_of_nonneg_right hS)
    (Real.log_nonneg (by linarith)) hf hN hz' hw

end LJ.Exp.Finite.Exact
