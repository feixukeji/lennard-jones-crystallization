import LJExp.Atlas.Pair

/-! # The entropy comparison in one row of the physical energy -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q n ℓ A B ε D : ℝ} {F : Plane → Plane → ℝ}
  {L : Response} {Y y : I → Plane} {M : ℕ} (s : Stars P q y)

def physical (u : I → Plane) (i : I) := siteFrame s i (u i)

def extraPay [Fintype I] (K : I → Prop) (y : I → Plane) (n : ℝ) (u : I → Plane) (i j : I) :=
  missing n 200 (pinsOf K) y i j * (‖u i‖^2+‖u j‖^2)

def edgeForm (y : I → Plane) (n : ℝ) (w : I → Plane) (i j : I) :=
  Deformation.weight n (length y i j)*‖w j-w i‖^2

def entry (Y : I → Plane) (F : Plane → Plane → ℝ) (u w : I → Plane) (i j : I) :=
  jet (F (Y j-Y i)) (u j-u i) (w j-w i)

def multiplier (n : ℝ) : ℝ := 200^n * 200^2

lemma multiplier_one (hn : 2 < n) : 1 ≤ multiplier n := by
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith))
    (by norm_num)

lemma form_nn (n : ℝ) (y w : I → Plane) (i j : I) : 0 ≤ edgeForm y n w i j := by
  have := aLJ_pos
  unfold edgeForm Deformation.weight length; positivity

lemma physical_sq (u : I → Plane) (i j : I) :
    ‖physical s u j - physical s u i‖^2 ≤ 2*(‖u i‖^2+‖u j‖^2) := by
  rw [norm_sub_rev]
  exact (norm_sq_sub_le _ _).trans_eq (by simp [physical])

lemma jet_rot {m n κ β : ℝ} {χ : ℝ → ℝ} {z : Plane}
    (U : Rotation) (h : Differentiable ℝ (Wz m n χ κ β (U z))) (u w : Plane) :
    jet (Wz m n χ κ β (U z)) (U u) (U w) = jet (Wz m n χ κ β z) u w := by
  have e : Wz m n χ κ β (U z) ∘ U = Wz m n χ κ β z := funext (Pinned.frame _ _ _ _ _ _ _)
  have he := fderiv_comp u (h (U u)) U.differentiableAt
  rw [e,LinearIsometryEquiv.fderiv] at he
  rw [jet,jet,Pinned.frame,he]; rfl

variable [Fintype I] (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
  (hq : q ≤ 1/10000) (hp : ∀ i, ¬K i → ¬P i) (hb : Buffered P y)

include hs hq hp hb in
lemma row_combine (z : Flag I) (g a : NZ → ℝ) (b c : I → ℝ)
    (hp₀ : ∀ v ∈ cut M, valid K y z.1 v → g v ≤ a v + b (target s z v))
    (hp₁ : ∀ v ∈ cut M, ¬valid K y z.1 v → g v ≤ a v)
    (hc : ∀ j, 0 ≤ c j)
    (ho : ∀ j, j ≠ z.1 → j ∉ used s K M z → 0 ≤ b j + c j) :
    ∑ v ∈ cut M, g v ≤ (∑ v ∈ cut M, a v) + ∑ j ∈ univ.erase z.1, (b j + c j) := by
  let t := (cut M).filter (valid K y z.1)
  have hsub : used s K M z ⊆ univ.erase z.1 := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨target_ne s hs hq hp hb (mem_filter.mp hv).2,mem_univ _⟩
  have he : ∑ v ∈ t, (b (target s z v)+c (target s z v)) =
      ∑ j ∈ used s K M z, (b j+c j) := by
    exact (sum_image (f := fun j => b j+c j)
      ((target_inj s hs hq hp hb z).mono (fun v hv => (mem_filter.mp hv).2))).symm
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun j => b j+c j)
    hsub (fun j hj hj' => ho j (mem_erase.mp hj).1 hj')
  rw [← he] at hu
  refine le_trans ?_ (add_le_add (le_refl _) hu)
  unfold t
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  split
  · exact (hp₀ v hv ‹_›).trans (by linarith only [hc (target s z v)])
  rw [add_zero]; exact hp₁ v hv ‹_›

variable {m κ β : ℝ} {χ : ℝ → ℝ}

def price (D ε ℓ : ℝ) := 2*unitCost D ε*(1+1/ℓ)^2

theorem row_bound (hn : 2 < n) (hl : 0 < ℓ) (he : 0 < ε) (hB : 0 < B)
    (hD : B * multiplier n ≤ D) (ha : A ≤ D) (h : uniform (Wz m n χ κ β) n ℓ B)
    (hx : Expansion (Wz m n χ κ β) n ℓ A L)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖Gen.resc ℓ Y i-Gen.resc ℓ Y j‖)
    (hq : q ≤ 1/10000) (hp : ∀ i, ¬K i → ¬P i) (hb : Buffered P (Gen.resc ℓ Y))
    (hM : ∀ i j, 20 * length (Gen.resc ℓ Y) i j ≤ M)
    (s : Stars P q (Gen.resc ℓ Y)) (z : Flag I) (u w : I → Plane) :
    let y := Gen.resc ℓ Y
    let G := Wz m n χ κ β
    ∑ v ∈ cut M, rest s K G ℓ L z v u w ≤
      (∑ v ∈ cut M, price D ε ℓ*pay s K n ℓ z v u) + ∑ j ∈ univ.erase z.1,
        (entry Y G (physical s u) (physical s w) z.1 j +
          ε*multiplier n*edgeForm y n (physical s w) z.1 j +
          2*(D+D^2/ε)*extraPay K y n u z.1 j) := by
  intro y G
  have hbd : B ≤ D := (le_mul_of_one_le_right hB.le (multiplier_one hn)).trans hD
  have hd := hB.trans_le hbd
  have hu (v : NZ) := (h.ideal hl v).mono (mul_le_mul_of_nonneg_right hbd (wt_pos _ _).le)
  refine row_combine s hs hq hp hb z _ _
    (fun j => entry Y G (physical s u) (physical s w) z.1 j +
      ε*multiplier n*edgeForm y n (physical s w) z.1 j)
    (fun j => 2*(D+D^2/ε)*extraPay K y n u z.1 j) ?_
    (fun v _ hv => unpaired s hl hd he hx ha z v hv (hu v) u w) ?_ ?_
  · intro v _ hv
    let j := target s z v
    have hj : j ≠ z.1 := target_ne s hs hq hp hb hv
    have hr := length_ge hs hj
    have hg := ((uniform.changed hl hn h hB.le s z v hr (target_ge s hs hq hp hb hv))).mono
      (mul_le_mul_of_nonneg_right hD (wt_pos _ _).le)
    have hh := paired s hl hd he hx ha z v hv (hu v) hg u w
    have e : jet (G (triPoint ℓ v.1+changeBase s ℓ z v)) (moved s z v u) (moved s z v w) =
        entry Y G (physical s u) (physical s w) z.1 j := by
      rw [changeBase_eq hl,moved,moved,twist_eq,twist_eq]
      rw [changeBase_eq hl] at hg
      exact jet_rot (flagFrame s z).symm (hg.1.differentiable (by norm_num)) _ _
    rw [e,moved_norm] at hh
    have hd' : 0 < length y z.1 j := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hr
    have hw : Vibration.wt n v ≤ multiplier n * Deformation.weight n (length y z.1 j) :=
      Deformation.weight_le hn hd' (by linarith only [target_le s z v,rad_pos v])
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw he.le)
      (sq_nonneg ‖physical s w j - physical s w z.1‖)
    unfold price edgeForm
    change _ - entry Y G _ _ _ _ ≤ _ + ε * _ * ‖physical s w j - physical s w z.1‖^2 at hh
    change _ ≤ _ + (entry Y G _ _ _ j + ε * _ * (_ * ‖physical s w j - physical s w z.1‖^2))
    linarith only [hh,ht]
  · intro j
    have := missing_nn n 200 (pinsOf K) y z.1 j
    unfold extraPay; positivity
  intro j hj hj'
  have h₁ := unused s hs hq hp hj (hM _ _) hj'
  let a := physical s u j-physical s u z.1
  let b := physical s w j-physical s w z.1
  let r := length y z.1 j
  have hr : 1/2 ≤ r := length_ge hs hj
  have hw : 0 ≤ Deformation.weight n r := by
    have : 0 < r := by linarith
    unfold Deformation.weight; positivity
  have hg := (h r hr _ (bond_length hl Y z.1 j)).mono (mul_le_mul_of_nonneg_right hbd hw)
  have hh := unpaired_error he hw (hg.2.1 a) (hg.2.2.1 a) b
  have hu' := mul_le_mul_of_nonneg_left (physical_sq s u z.1 j)
    (by positivity : 0 ≤ (D+D^2/ε)*Deformation.weight n r)
  have he' := mul_le_mul_of_nonneg_left (multiplier_one hn)
    (by positivity : 0 ≤ ε*Deformation.weight n r*‖b‖^2)
  dsimp only [entry,jet,extraPay,edgeForm,G]
  rw [missing,ite_eq_left h₁]
  unfold a b r at *
  linarith only [hh,hu',he']

end LJ.Exp.Atlas
