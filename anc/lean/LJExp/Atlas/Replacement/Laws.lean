import LJExp.Atlas.Replacement.Estimate

/-! # Uniform marginals for the work comparison -/

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open Labels (Stars Flag Locked)
open LJ.Exp.Euclidean (Vec dim pack potential prob centered Coupled SmoothEnergy)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {q n ℓ c C R b : ℝ}
  {m κ β tp : ℝ} {χ : ℝ → ℝ} {y : I → Plane} (s : Stars (Gap.far K y R) q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {M : ℕ} [NeZero M]

lemma enlarge {F : (I → Plane) → ℝ} (h : Pinned.Moments F b) (hb : b ≤ C) :
    Pinned.Moments F C :=
  ⟨h.cont,h.int,h.pos,fun i => (h.site i).mono (mul_le_mul_of_nonneg_right hb h.pos.le)⟩

theorem torus_input (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η c b : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 0 < b ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      t ∈ Icc (1-η) tp →
      let ℓ := ell m n t
      let F := Kper m n χ κ β ℓ M
      let T := Vibration.energy m n χ κ β ℓ M
      let u := mass M/2
      Pinned.Moments T (b*Pinned.H M) ∧
      SmoothEnergy (Euclidean.lift (potential F u)) ∧
      (∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x) ∧
      potential F u = T ∧ centered (prob (potential F u)) := by
  obtain ⟨k₁,e₁,c,_,hk₁,he₁,he,hc,_,h₁⟩ := Euclidean.torus_laws hn hm hχ htp
  refine ⟨min k₁ (1/8),e₁,c,Pinned.factor c,by positivity,he₁,he,hc,Pinned.factor_pos hc,?_⟩
  filter_upwards [h₁] with M h
  intro inst κ β t hk hk' hβ ht ℓ F T u
  obtain ⟨_,hlo,hst,hpot⟩ := h hk (hk'.trans (min_le_left _ _)) hβ ht
  have hu := half_pos (mass_pos M)
  have hl : 0 < ℓ := ell_pos hn hm (by linarith [ht.1])
  have h₀ (x) : 0 ≤ F x := (hlo x).1
  have hf := continuous_Kper m n hχ hk (hk'.trans (min_le_right _ _)) hβ hl M
  have hmo := Pinned.torus_moments hc hst hf h₀
  rw [Pinned.moment_eq] at hmo
  obtain ⟨eq,sm,hM⟩ := hpot u hu
  have e : Euclidean.massive F u = T := by
    funext x
    rw [Euclidean.massive,show u = mass M/2 from rfl,div_mul_eq_mul_div]; rfl
  exact ⟨hmo,by rw [eq]; exact sm,hst,eq.trans e,
    Euclidean.center_prob hf h₀ hu (by rw [eq]; exact hM)⟩

def pointPrice (c : ℝ) := Deformation.variance c (2*logFactor)

lemma pointPrice_pos (hc : 0 < c) : 0 < pointPrice c :=
  variance_pos hc (mul_pos (by norm_num) logFactor_pos)

theorem graph_input (hc : 0 < c) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hR : 0 ≤ R) (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (ht : ∀ x, Locked K (T x)) {F : (J → Plane) → ℝ}
    (cf : Continuous F) (pf : ∀ x, 0 ≤ F x)
    (hg : ∀ x v, c*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (hk : SmoothEnergy (Euclidean.lift (potential F (mass M/2)))) :
    let Q := prob (potential F (mass M/2))
    IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧ centered Q ∧
    ∀ i, Mean Q (fun x => ‖pulled T x i‖^2) (pointPrice c * Pinned.H M) := by
  intro Q
  have hu := half_pos (mass_pos M)
  have hm := Euclidean.potential_moments cf pf (fun x w =>
    (mul_nonneg hc.le (Intrinsic.gradient_nn s _)).trans (hg x w)) hu
  have hQ := Euclidean.gibbs hm
  refine ⟨hQ.1,Euclidean.gibbs_second hk hQ,Euclidean.center_prob cf pf hu hm,?_⟩
  have h₁ (w) (i) := intrinsic_point s hs (Pressure.buffer hR s) (free_active hR) (ht w) hpin hd i
  have h₂ := logScale_pos (Nat.cast_nonneg (α := ℝ) M)
  have h₃ : logScale M ≤ logFactor*Pinned.H M := logScale_le (Nat.cast_nonneg _) le_rfl
  intro i
  refine (measured s hu hc cf pf hm hk hg (mul_pos (by norm_num) h₂) h₁ i).mono ?_
  unfold pointPrice Deformation.variance
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 4)) hc.le)
      (by positivity)).trans_eq (by ring)

variable {A B D a : ℝ} {d : ℕ} {L : Response}

set_option maxHeartbeats 850000 in
theorem graph_error (hn : 2 < n) (hl : 0 < ℓ) (hle : ℓ ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b) (hD : 0 ≤ D)
    (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (ht : ∀ x, Locked K (T x))
    {F : (J → Plane) → ℝ} (cf : Continuous F) (pf : ∀ x, 0 ≤ F x)
    (hg : ∀ x v, b*Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x)
    (hk : SmoothEnergy (Euclidean.lift (potential F (mass M/2))))
    {H : (Tor M → Plane) → ℝ} (hc : 0 < c) (hC : 0 < C)
    (hm : Pinned.Moments (Vibration.energy m n χ κ β ℓ M) (C*Pinned.H M))
    (hh : SmoothEnergy (Euclidean.lift (potential H (mass M/2))))
    (hh' : ∀ x v, c*gradSq v ≤ H (x+v)+H (x-v)-2*H x)
    (htor : potential H (mass M/2) = Vibration.energy m n χ κ β ℓ M)
    (hz : centered (prob (potential H (mass M/2))))
    (hlocal : ∀ (z : Flag I) (j : ℕ), 1 ≤ j → d*j ≤ M →
      deep K y z.1 (d*(j:ℝ)) →
      ∃ μ, Coupled (prob (potential F (mass M/2))) (prob (potential H (mass M/2))) μ ∧
        Mean μ (fun x => Pressure.G (Gap.box j)
          (Pressure.field s z (T ((pack J).symm x.1)) -
            Pressure.periodic M ((pack (Tor M)).symm x.2))) D) :
    -(∫ x, first s (Wz m n χ κ β) ℓ L M (pulled T x) ∂prob (potential F (mass M/2))) -
      prediction s m n χ κ β ℓ L M ≤
      estimate d n a A B c (max C (pointPrice b)) D/12 *
        (Labels.kCount K+Labels.strain q y)*Pinned.H M := by
  obtain ⟨hp,hQ,hz',hx⟩ := graph_input s hb hs hR hpin hd ht cf pf hg hk
  have h₁ := zero_le_one.trans (Pinned.H_one M)
  exact expectation s hn hl hle hA hB (hC.le.trans (le_max_left _ _)) hD h hf hs hq hR hpin hd
    (enlarge hm (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁))
    (fun i => (hx i).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) h₁)) hQ hz' hc hh hh'
    htor hz d hlocal

end LJ.Exp.Atlas.Replacement
