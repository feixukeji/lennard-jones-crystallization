import LJExp.Six.Charge

/-! # Mean squared strain from the grand excess

Use the square comparison of `LJExp.Rescale.Window` for the sum over
separated probes. As in `LJExp.ExcessDensity`, only the attraction
across the boundary must be estimated in expectation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Low LJ.Local

variable {m n β μ μ₁ μ₂ t L D c q η : ℝ} {P : Measure Config}

private lemma integrated (hn : 2 < n) (hm : n < m) (hβ : 0 < β)
    (hP : IsGibbs m n β μ P) (hL : 0 ≤ L) {f : Config → ℝ} (hi : Integrable f P)
    (hA : ∫⁻ S, GB.attr D n L S ∂P ≠ ⊤)
    (h : ∀ S : Config, GB.attr D n L S ≠ ⊤ →
      c * f S ≤ 4 * (rootedEnergy m n L S - muT m n t * (S.meas (Local.square 0 L)).toReal +
        (pT m n t + η) * L^2 + (GB.attr D n L S).toReal / 2)) :
    c * (∫ S, f S ∂P) ≤ 4 * ((energyDensity m n P - muT m n t * (density P).toReal +
      pT m n t + η) * L^2 + (∫⁻ S, GB.attr D n L S ∂P).toReal / 2) := by
  have := hP.prob
  have hs := gibbsStationary m n β μ hn hm hβ P hP
  have hρ := GB.density_ne_top hn hm (toLowGibbs hn hm hβ hP) hs hβ
  have hN := intensity_eq hs hρ (measurableSet_square 0 L)
  rw [volume_square _ hL] at hN
  have hNt : ∫⁻ S, S.meas (Local.square 0 L) ∂P ≠ ⊤ := by rw [hN]; finiteness
  have hma := GB.measurable_attr D n L
  have hmn := GB.measurable_cnt 0 L
  have hlt := ae_lt_top hma hA
  have iA := integrable_toReal_of_lintegral_ne_top hma.aemeasurable hA
  have iN := integrable_toReal_of_lintegral_ne_top hmn.aemeasurable hNt
  obtain ⟨iU, hU⟩ := rootedEnergy_mean hn hm hβ hP hs hL
  have i1 := iU.sub' (iN.const_mul (muT m n t))
  have i2 := i1.fun_add (integrable_const ((pT m n t + η) * L^2))
  have h1 := integral_mono_ae (hi.const_mul c) ((i2.fun_add (iA.div_const 2)).const_mul 4)
    (hlt.mono fun S hS => h S hS.ne)
  rw [integral_const_mul, integral_const_mul, integral_add i2 (iA.div_const 2),
    integral_add i1 (integrable_const _), integral_sub iU (iN.const_mul _),
    integral_const_mul, hU, integral_toReal hmn.aemeasurable (ae_lt_top hmn hNt), hN,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), integral_const, integral_div,
    integral_toReal hma.aemeasurable hlt, probReal_univ, one_smul] at h1
  exact h1.trans (le_of_eq (by ring))

private lemma small_attr (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (hD : 0 < D)
    (hP : IsGibbs m n β μ P) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      ∫⁻ S, GB.attr D n L S ∂P ≤ ENNReal.ofReal (η * L^2) := by
  have hs := gibbsStationary _ _ _ _ hn hm hβ P hP
  obtain ⟨K, _, hA⟩ := GB.attr_small hn hm (toLowGibbs hn hm hβ hP) hs hβ hD
  have hlim := (GB.attr_rate hn).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0:ℝ), hlim.eventually (gt_mem_nhds hη)] with L hL he
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at he
  exact (hA L hL.le).trans (ENNReal.ofReal_le_ofReal he.le)

lemma shell_excess (hn : 2 < n) (hm : n < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 < t → ∀ {β μ : ℝ} {P : Measure Config},
      0 < β → IsGibbs m n β μ P → ∀ q : ℝ, 0 ≤ q → q ≤ 1/50 →
      c * (∫ S, shell (ell m n t) q 0 S ^ 2 ∂P) ≤
        4 * (6*Gen.spacing m n)^2 *
          (energyDensity m n P - muT m n t * (density P).toReal + pT m n t) := by
  obtain ⟨c,hc,h⟩ := charge_free hn hm
  obtain ⟨D,hD,hV⟩ := GB.V_ge hn hm
  refine ⟨c,hc,?_⟩
  intro t ht β μ P hb hP q hq hq'
  have ha := Gen.spacing_pos hn hm
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  have hs := gibbsStationary _ _ _ _ hn hm hb P hP
  let a := Gen.spacing m n
  let b := energyDensity m n P - muT m n t * (density P).toReal + pT m n t
  let u := ∫ S, shell (ell m n t) q 0 S ^ 2 ∂P
  have est (η : ℝ) (hη : 0 < η) : c*u ≤ 4 * (6*a)^2 * (b + 2*η) := by
    have hlim : Tendsto (fun N : ℕ => 6*a*N) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by unfold a; positivity)
    obtain ⟨N, hN, h1, h2⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (hlim.eventually ((Rescale.compressed_excess hn hm ht hη).and
        (small_attr hn hm hb hD hP hη)))).exists
    let L := 6*a*N
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hL : 0 < L := by unfold L a; positivity
    obtain ⟨hi,he⟩ := samples_int hs hq (ell m n t) a N
    have h3 := integrated (t := t) (η := η) (c := c) hn hm hb hP hL.le hi
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) (by
        intro S hS
        have hx := ptsL_injective L S
        have he1 := h1 _ hx (fun i j => by
          have hj := (ptsL_mem L S i).2 j
          simp only [PiLp.zero_apply, zero_add] at hj
          exact ⟨hj.1,hj.2.le⟩)
        have he2 := Static.energy_le hn hm S hD hV hS
        rw [EF_im hn hm hx] at he2
        rw [← card_ptsL, ENNReal.toReal_natCast]
        refine (h _ hl (ell_le hn hm ht.le) q hq' S N).trans ?_
        unfold L a at *
        linarith only [he1,he2])
    rw [he] at h3
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    change c * ((N:ℝ)^2 * u) ≤ 4 * ((b+η)*L^2 + (∫⁻ S, GB.attr D n L S ∂P).toReal / 2) at h3
    have h5 : c * ((N:ℝ)^2 * u) ≤ 4 * ((b+2*η)*L^2) := by
      linarith [show 0 ≤ η * L^2 by positivity]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hN')
    unfold L at h5
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := est (ε/(8*(6*a)^2)) (by unfold a; positivity)
  rw [show 4 * (6*a)^2 * (b + 2*(ε/(8*(6*a)^2))) = 4*(6*a)^2*b + ε by
    have ha' : 0 < a := ha
    field_simp; ring] at h1
  exact h1

end LJ.Exp.Six
