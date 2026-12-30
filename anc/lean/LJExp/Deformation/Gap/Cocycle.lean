import LJExp.Deformation.Gap.Modes

/-! # Compatible complex amplitudes on a box of bond directions

Use one independent vector per offset, including all the long offsets of
the cutoff. Compatibility on each step of a lattice path is a three-term
identity. It determines the field from the two basis vectors.
-/

open Finset
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu)

abbrev Amp := Fin 2 → ℂ
abbrev Wave := ℝ × ℝ
abbrev ex : Site := (1,0)
abbrev ey : Site := (0,1)
def box (N : ℕ) := Finset.Icc ((-(N:ℤ),-(N:ℤ)) : Site) ((N:ℤ),(N:ℤ))

variable {N : ℕ} {k : Wave} {F : Site → Amp}

lemma mem_box (v : Site) : v ∈ box N ↔
    (-(N:ℤ) ≤ v.1 ∧ v.1 ≤ N) ∧ (-(N:ℤ) ≤ v.2 ∧ v.2 ≤ N) := by
  rw [box,Finset.mem_Icc]
  change ((-(N:ℤ) ≤ v.1 ∧ -(N:ℤ) ≤ v.2) ∧ v.1 ≤ N ∧ v.2 ≤ N) ↔ _
  tauto

lemma box_cut {v : NZ} (hv : v ∈ cut N) : v.1 ∈ box N := by
  have h := mem_cut.mp hv
  have hr : Vibration.rad v ^ 2 = (v.1.1:ℝ)^2 + v.1.1*v.1.2 + (v.1.2:ℝ)^2 := by
    rw [Vibration.rad,norm_triPoint_sq,hexNat_cast,one_pow,one_mul]
  have h₂ := pow_le_pow_left₀ (rad_pos v).le h 2
  rw [hr] at h₂
  have ha : (v.1.1:ℝ)^2 ≤ (N:ℝ)^2 := by
    nlinarith [sq_nonneg ((v.1.1:ℝ) + 2*v.1.2)]
  have hb : (v.1.2:ℝ)^2 ≤ (N:ℝ)^2 := by
    nlinarith [sq_nonneg (2*(v.1.1:ℝ) + v.1.2)]
  rw [mem_box]
  have hh (x : ℤ) (hx : (x:ℝ)^2 ≤ (N:ℝ)^2) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    have := abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs] : |(x:ℝ)|^2 ≤ (N:ℝ)^2) (by positivity))
    exact_mod_cast this
  exact ⟨hh _ ha,hh _ hb⟩

lemma box_unit (hN : 1 ≤ N) (i : Fin 6) : eu i ∈ box N := by
  rw [mem_box]
  fin_cases i <;> norm_num [eu] <;> omega

lemma box_ex (hN : 1 ≤ N) : ex ∈ box N := box_unit hN 0
lemma box_ey (hN : 1 ≤ N) : ey ∈ box N := box_unit hN 1

private lemma interval_induction (N : ℕ) (P : ℤ → Prop) (h : P 0)
    (step : ∀ a, -(N:ℤ) ≤ a → a+1 ≤ N → (P a ↔ P (a+1))) :
    ∀ a, -(N:ℤ) ≤ a → a ≤ N → P a := by
  intro a
  induction a using Int.induction_on with
  | zero => exact fun _ _ => h
  | succ a ih =>
    intro ha hb
    exact (step _ (by omega) hb).mp (ih (by omega) (by omega))
  | pred a ih =>
    intro ha hb
    have he := step _ ha (by omega)
    rw [sub_add_cancel] at he
    exact he.mpr (ih (by omega) (by omega))

lemma box_induction (N : ℕ) (P : Site → Prop) (h : P 0)
    (step : ∀ v ∈ box N, ∀ w, w = ex ∨ w = ey → v+w ∈ box N → (P v ↔ P (v+w))) :
    ∀ v ∈ box N, P v := by
  rintro ⟨a,b⟩ hv
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := (mem_box _).mp hv
  have h₁ : P (a,0) := by
    refine interval_induction N (fun x => P (x,0)) h (fun x hx hx' => ?_) a ha ha'
    simpa [ex] using step (x,0) (by rw [mem_box]; simp; omega) ex (.inl rfl)
      (by rw [mem_box]; simp [ex]; omega)
  refine interval_induction N (fun y => P (a,y)) h₁ (fun y hy hy' => ?_) b hb hb'
  simpa [ey] using step (a,y) (by rw [mem_box]; exact ⟨⟨ha,ha'⟩,hy,by omega⟩) ey (.inr rfl)
    (by rw [mem_box]; simp [ey]; omega)

def phase (k : Wave) (v : Site) := chS (-v) k
lemma phase_add (k : Wave) (v w : Site) : phase k (v+w) = phase k v * phase k w := by
  rw [phase,neg_add,chS_add]; rfl
@[simp] lemma phase_zero (k : Wave) : phase k 0 = 1 := by simp [phase]

def Compatible (N : ℕ) (k : Wave) (F : Site → Amp) : Prop :=
  ∀ v ∈ box N, ∀ w ∈ box N, v+w ∈ box N → F (v+w) = F v + phase k v • F w

lemma Compatible.zero (h : Compatible N k F) : F 0 = 0 := by
  have h₀ : (0:Site) ∈ box N := by simp [mem_box]
  simpa using h 0 h₀ 0 h₀ (by simpa using h₀)

lemma Compatible.ext (h : Compatible N k F) (hN : 1 ≤ N)
    {G : Site → Amp} (hg : Compatible N k G) (hx : F ex = G ex) (hy : F ey = G ey) :
    ∀ v ∈ box N, F v = G v := by
  refine box_induction N (fun v => F v = G v) (h.zero.trans hg.zero.symm) ?_
  intro v hv w hw hvw
  have h₁ : w ∈ box N := by rcases hw with rfl|rfl; exact box_ex hN; exact box_ey hN
  have h₂ : F w = G w := by rcases hw with rfl|rfl; exact hx; exact hy
  rw [h v hv w h₁ hvw,hg v hv w h₁ hvw,h₂]
  simp

def re (x : Amp) : Plane := WithLp.toLp 2 fun i => (x i).re
def im (x : Amp) : Plane := WithLp.toLp 2 fun i => (x i).im
def oscillation (k : Wave) (x : Amp) (v : Site) := (phase k v - 1) • x

lemma Compatible.affine (h : Compatible N k F) (hN : 1 ≤ N)
    (hx : phase k ex = 1) (hy : phase k ey = 1) :
    ∀ v ∈ box N, re (F v) = Gap.affine (re (F ex)) (re (F ey)) v ∧
      im (F v) = Gap.affine (im (F ex)) (im (F ey)) v := by
  have hp : ∀ v ∈ box N, phase k v = 1 := by
    refine box_induction N (fun v => phase k v = 1) (phase_zero k) ?_
    intro v _ w hw _
    rcases hw with rfl|rfl <;> simp [phase_add,hx,hy]
  let G := fun v : Site => (v.1:ℂ) • F ex + (v.2:ℂ) • F ey
  have hg : Compatible N k G := by
    intro v hv w _ _
    rw [hp v hv,one_smul]
    simp only [G,Prod.fst_add,Prod.snd_add,Int.cast_add,add_smul]; abel
  intro v hv
  rw [h.ext hN hg (by simp [G,ex]) (by simp [G,ey]) v hv]
  constructor <;> ext a <;> simp [re,im,G,Gap.affine,Complex.mul_re,Complex.mul_im]

lemma Compatible.oscillatory (h : Compatible N k F) (hN : 1 ≤ N)
    (hne : ¬(phase k ex = 1 ∧ phase k ey = 1)) :
    ∃ x : Amp, ∀ v ∈ box N, F v = oscillation k x v := by
  obtain ⟨b,hb,hb'⟩ : ∃ b : Site, (b = ex ∨ b = ey) ∧ phase k b ≠ 1 := by
    by_cases h₁ : phase k ex = 1
    · exact ⟨ey,.inr rfl,fun he => hne ⟨h₁,he⟩⟩
    exact ⟨ex,.inl rfl,h₁⟩
  let x := (phase k b - 1)⁻¹ • F b
  have hg : Compatible N k (oscillation k x) := by
    intro v _ w _ _
    ext i
    simp only [oscillation,phase_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he (w : Site) (hw : w = ex ∨ w = ey) : F w = oscillation k x w := by
    by_cases hwb : w = b
    · rw [hwb,oscillation]; exact (smul_inv_smul₀ (sub_ne_zero.mpr hb') (F b)).symm
    have hv : b+w ∈ box N := by
      rcases hb with rfl|rfl <;> rcases hw with rfl|rfl <;>
        simp [ex,ey,mem_box] at hwb ⊢ <;> omega
    have hb₀ : b ∈ box N := by rcases hb with rfl|rfl; exact box_ex hN; exact box_ey hN
    have hw₀ : w ∈ box N := by rcases hw with rfl|rfl; exact box_ex hN; exact box_ey hN
    have h₁ := (h b hb₀ w hw₀ hv).symm.trans
      ((congrArg F (add_comm b w)).trans (h w hw₀ b hb₀ (by rwa [add_comm])))
    ext i
    have h₂ := congrFun h₁ i
    simp only [oscillation,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₂ ⊢
    have := sub_ne_zero.mpr hb'
    field_simp
    linear_combination h₂
  exact ⟨x,h.ext hN hg (he _ (.inl rfl)) (he _ (.inr rfl))⟩

end LJ.Exp.Deformation.Gap
