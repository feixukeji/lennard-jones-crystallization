import LJExp.Deformation.Gap.Cover

/-! # Perturbing and truncating the physical Hessian -/

open Filter Topology Finset
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration

variable {m n ℓ a ε r : ℝ} {N : ℕ}

lemma quad_rotate (m n : ℝ) (U : Rotation) (z d : Plane) :
    quad m n (U z) (U d) = quad m n z d := by
  simp only [quad,bf_HV,bf_pH,U.norm_map,U.inner_map_map]

private lemma power_bound {p : ℝ} (hp : 0 < p) {z : Plane} (hz : z ≠ 0) (d : Plane) :
    |bf (pH (p/2) z) d d| ≤ qConst p * ‖z‖^(-p) * (‖d‖/‖z‖)^2 := by
  have h := norm_pos_iff.mpr hz
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z d) 2
  rw [sq_abs,mul_pow] at h₁
  have h₂ : (inner ℝ z d / ‖z‖^2)^2 ≤ ‖d‖^2 / ‖z‖^2 := by
    rw [div_pow]; field_simp; linarith only [h₁]
  rw [bf_pH,sq_rpow _ h,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h _),div_pow ‖d‖,mul_comm (qConst p),
    mul_assoc _ (qConst p)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos h (-p)).le
  have h₃ : 0 ≤ p * (‖d‖^2 / ‖z‖^2) := by positivity
  have h₄ : 0 ≤ p*(p+2) * (inner ℝ z d / ‖z‖^2)^2 := by positivity
  rw [abs_le,qConst]
  constructor <;> linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p*(p+2))]

lemma quad_decay (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z d : Plane, z ≠ 0 →
      |quad m n z d| ≤ C * decay m n z * (‖d‖/‖z‖)^2 := by
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hd := sub_pos.mpr hm
  have h₁ : 0 < qConst m := by unfold qConst; positivity
  have h₂ : 0 < qConst n := by unfold qConst; positivity
  refine ⟨(n*qConst m + m*qConst n)/(m-n),by positivity,fun z d hz => ?_⟩
  rw [quad,bf_HV,abs_div,abs_of_pos hd,div_le_iff₀ hd,decay]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hn',abs_of_pos hm']
  refine (add_le_add (mul_le_mul_of_nonneg_left (power_bound hm' hz d) hn'.le)
    (mul_le_mul_of_nonneg_left (power_bound hn' hz d) hm'.le)).trans ?_
  field_simp
  have := norm_pos_iff.mpr hz
  nlinarith only [show 0 ≤ (n*qConst m*‖z‖^(-n)+m*qConst n*‖z‖^(-m))*‖d‖^2 by positivity,
    show 0 ≤ n*qConst m*‖z‖^(-n)+m*qConst n*‖z‖^(-m) by positivity]

lemma erase_weight (n r : ℝ) (y u : Fin N → Plane) :
    (∑ i, ∑ j ∈ univ.erase i, if r ≤ length y i j then
      weight n (length y i j)*‖u j-u i‖^2 else 0) =
    ∑ i, ∑ j ∈ @Finset.erase (Fin N) (fun a b => Classical.propDecidable (a=b)) univ i,
      if r ≤ length y i j then weight n (length y i j)*‖u j-u i‖^2 else 0 :=
  sum_congr rfl fun _ _ => sum_congr (by ext; simp) fun _ _ => rfl

theorem tail_bound (hn : 2 < n) (hm : n < m) (ha : 0 < a) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {ℓ r : ℝ}, a ≤ ℓ → R ≤ r →
      ∀ {N : ℕ} (Y v : Fin N → Plane) (K : Fin N → Prop),
        let y := Gen.resc ℓ Y
        (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → Buffered K y → Labels.Locked K v →
        |harmonic m n Y v - finiteForm m n ℓ r Y v| ≤ ε * shortSq y v := by
  obtain ⟨C,hC,h⟩ := quad_decay hn hm
  let D := C * decayConst m n a
  have hD := mul_pos hC (decayConst_pos m n ha)
  obtain ⟨R,hR,ht⟩ := physical_tail hn (div_pos he hD)
  refine ⟨R,hR,?_⟩
  intro ℓ r hl hr N Y v K y hs hc hv
  have hl' := ha.trans_le hl
  have hh := ht hs hc hv
  rw [← erase_weight] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hD.le
  rw [← mul_assoc,mul_div_cancel₀ _ hD.ne'] at hh'
  refine le_trans ?_ hh'
  simp only [harmonic,finiteForm,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
  rw [show length y i j = _ from length_eq hl' Y i j]
  split
  · rw [sub_self,abs_zero]
    have hp : 0 < D := hD
    unfold weight; split <;> positivity
  · rename_i hx
    have hx' := hr.trans (not_le.mp hx).le
    rw [sub_zero,ite_eq_left hx']
    have hs' := sep_length hl' hs i j (mem_erase.mp hj).1
    have hz : Y j-Y i ≠ 0 := by intro hz; rw [hz,norm_zero,zero_div] at hs'; norm_num at hs'
    refine (h _ _ hz).trans ?_
    rw [mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (physical_decay hn hm ha hl hs' _) hC.le

private lemma quad_cont (m n : ℝ) {z : Plane} (hz : z ≠ 0) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ d : Plane, |quad m n w d - quad m n z d| ≤ ε*‖d‖^2 := by
  have h : ∀ᶠ w in 𝓝 z, ∀ i j, |HV m n w i j - HV m n z i j| ≤ ε/4 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa using (((continuousAt_HV m n hz i j).sub continuousAt_const).abs.eventually
      (ge_mem_nhds (show |HV m n z i j - HV m n z i j| < ε/4 by simp [he])))
  filter_upwards [h] with w hw d
  rw [quad,quad,← bf_sub_mat,bf]
  have h₁ (i j : Fin 2) : |d i*d j*(HV m n w - HV m n z) i j| ≤ ‖d‖*‖d‖*(ε/4) := by
    rw [abs_mul,abs_mul,Matrix.sub_apply]
    exact mul_le_mul (mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le d i)
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le d j) (abs_nonneg _) (norm_nonneg _))
      (hw _ _) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h₁ i j)).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem small_variation (m n : ℝ) (ha : 0 < a) (N : ℕ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ ℓ in 𝓝 a, ∀ v ∈ cut N, ∀ w : Plane,
      ‖w-triPoint 1 v.1‖ ≤ 2*η → ∀ d : Plane,
      |Q m n a v d - quad m n (ℓ • w) d| ≤ ε * ‖d‖^2 := by
  have ht : ∀ᶠ x : ℝ × Plane in 𝓝 (a,0), ∀ v : ↥(cut N), ∀ d : Plane,
      |quad m n (x.1 • (x.2 + triPoint 1 v.1.1)) d - Q m n a v.1 d| ≤ ε * ‖d‖^2 := by
    refine eventually_all.mpr fun v => ?_
    have hc : Continuous (fun x : ℝ × Plane => x.1 • (x.2 + triPoint 1 v.1.1)) := by fun_prop
    have h₁ := hc.tendsto (a,0)
    simp only [zero_add,← Local.triPoint_smul] at h₁
    exact h₁.eventually (quad_cont m n (triPoint_ne_zero ha v.1.2) he)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r/4,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr] with ℓ hℓ v hv w hw d
  have hh := h (a := (ℓ,w-triPoint 1 v.1)) (by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨hℓ,by linarith⟩) ⟨v,hv⟩ d
  simpa only [sub_add_cancel,abs_sub_comm] using hh

end LJ.Exp.Deformation.Gap
