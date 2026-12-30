import LJExp.Deformation.Gap.Rows

/-! # Localisation of the harmonic gap

First fix the interaction cutoff and the circulation penalty, then a
period large compared with the resulting seam constant. Only now choose
the radius and accuracy of the stars. All of these choices are independent
of the number of physical sites.
-/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration

variable {m n a : ℝ}

private lemma collect {c H T f A E W b X Z L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hT : 0 ≤ T) (hb : 0 < b)
    (hw : b*W ≤ c*L) (he : E*A ≤ c)
    (h₁ : 0 ≤ X + b*Z) (h₂ : X ≤ L^2 * (6*f + (E*A - 6*c)*T))
    (h₃ : Z ≤ W*L*T) (h₄ : |H-f| ≤ c/4*T) : c/4*T ≤ H := by
  have hf : 0 ≤ 6*f - 4*c*T := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hL)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hb.le,
      mul_le_mul_of_nonneg_right hw (mul_nonneg hL.le hT),
      mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg L) hT)]
  linarith only [hf,(abs_le.mp h₄).1,mul_nonneg hc.le hT]

theorem local_harmonic (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hA : a ≤ Gen.spacing m n) :
    ∃ c R q : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
      ∀ᶠ ℓ in 𝓝 a, ∀ {J : ℕ} (Y : Fin J → Plane) (K : Fin J → Prop),
      let y := Gen.resc ℓ Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
      ∀ u, Labels.Locked K u → c * shortSq y u ≤ harmonic m n Y u := by
  obtain ⟨c,hc,h⟩ := independent_edges hn hm ha hA
  obtain ⟨r,hr,htail⟩ := tail_bound hn hm (half_pos ha) (show 0 < c/4 by positivity)
  have ht : Tendsto (fun j : ℕ => 4*j+2) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  obtain ⟨j,hj,hj'⟩ := ((ht.eventually h).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r))).exists
  let N := 4*j+2
  have hN : 4 ≤ N := by
    have : 1 ≤ j := by exact_mod_cast hr.trans hj'
    unfold N
    omega
  have hr' : r ≤ (N:ℝ)/4 := by unfold N; push_cast; linarith
  obtain ⟨b,hb,hform⟩ := hj
  let ξ := c/(ampCost N+1)
  have hA' := ampCost_nn N
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ * ampCost N ≤ c := by
    unfold ξ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (b * wrapCost N / c))
  obtain ⟨hM',hw⟩ := max_lt_iff.mp hM
  let inst : NeZero M := ⟨(show 0 < M by exact_mod_cast hM').ne'⟩
  have hw' : b*wrapCost N ≤ c*M := by rw [div_lt_iff₀ hc] at hw; linarith
  obtain ⟨η,hη,hvar⟩ := small_variation m n ha N hξ
  have hchoose : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1/10 ∧ ε ≤ η := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num)),mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds hη)] with ε h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ε,hclear,he',he,hη'⟩ := ((clear_small j).and hchoose).exists
  let L := depth M N
  let R : ℝ := 8*L+4
  let q := min (1/50) (ε / (4*(L:ℝ)^2 + L + 1))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1/50 := min_le_left _ _
  have hsm : 4*q*(L:ℝ)^2 + q*L ≤ ε := by
    have hq₁ : q ≤ ε / (4*(L:ℝ)^2 + L + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hq₁
    linarith
  have hR : 4 ≤ R := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨c/4,R,q,by positivity,hR,hq,hq',?_⟩
  filter_upwards [hvar,eventually_gt_nhds (half_lt_self ha)] with ℓ hv hl
  intro J Y K y hs hclean u hu
  have hl' := (half_pos ha).trans hl
  have hbuf : Buffered K y := hclean.mono hq' (by linarith : 2 ≤ R)
  have herr := htail hl.le hr' Y u K hs hbuf hu
  obtain ⟨s⟩ : Nonempty (System K y q L) := stars hclean hq'
  choose U hU hu' using make_chart s hq hsm
  let p := fun z => (patch s u (U z) z : Site → Tor M → Plane)
  let X := fun i z => augmented m n a N c (atSite (p z) i)
  let Z := fun i z => cost N (p z) i
  have h₁ : 0 ≤ (∑ i, ∑ z, X i z) + b * (∑ i, ∑ z, Z i z) := by
    have hsum := sum_nonneg (s := univ) fun z _ => hform M (p z)
    rw [sum_comm] at hsum
    simpa only [sum_add_distrib,← mul_sum] using! hsum
  have h₂ (i : Tor M) : ∑ z, X i z ≤
      6 * finiteForm m n ℓ (N/4) Y u + (ξ*ampCost N - 6*c) * shortSq y u :=
    rows hl' hN he hclear hξ c (fun v hv' w hw =>
      hv v hv' w (hw.trans (mul_le_mul_of_nonneg_left hη' (by norm_num)))) hu U hU hu' i
  have hsum := sum_le_sum (s := univ) fun i _ => h₂ i
  rw [sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow] at hsum
  have h₃ : ∑ i, ∑ z, Z i z ≤ wrapCost N * M * shortSq y u :=
    window_cost hu' he hs hu
  exact collect hc hM' (shortSq_nn y u) hb hw' hξ' h₁ hsum h₃ herr

end LJ.Exp.Deformation.Gap
