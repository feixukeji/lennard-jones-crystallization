import LJExp.Finite.VolumeScale

/-!
# Minorant gaps per period

For an arbitrary finite set of bonds, replicating the bonds in the deep
copies of a block gives a bound by the excess per period. We use only the
finite-configuration minorant and convergence of the block boundary error.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Exp.Finite

open Low (Site SPair IsCfg)
open Gen (pY pv blk blkConf supN)

variable {m n a c : ℝ} {P : SPair m n a}

private lemma block_pairs (C : PeriodicConfig) (P : SPair m n a)
    (T : Finset (Plane × Plane))
    (hT : ∀ p ∈ T, centralPair (range C.pts) (range (pY C)) p)
    (hcfg : ∀ M : ℕ, IsCfg P c (range (blkConf C M)) (Gen.excess m n (blkConf C M))) :
    ∃ k : ℕ, ∀ M : ℕ, 2 * k ≤ M →
      ((M : ℝ) - 2 * k) ^ 2 * (∑ p ∈ T, P.w (p.1 - p.2)) ≤
        2 * Gen.excess m n (blkConf C M) := by
  classical
  choose f hf using (fun p : T => (hT p.1 p.2).2.1)
  let k := T.attach.sup fun p => supN (f p).2
  refine ⟨k, fun M hM => ?_⟩
  let D := Finset.Ico (k : ℤ) (M - k) ×ˢ Finset.Ico (k : ℤ) (M - k)
  have hc : (D.card : ℝ) = ((M : ℝ) - 2 * k) ^ 2 := by
    have e : D.card = (M - 2 * k) ^ 2 := by
      have : ((M : ℤ) - k - k).toNat = M - 2 * k := by omega
      simp [D, this, pow_two]
    rw [e]; push_cast [Nat.cast_sub hM]; ring
  let g := fun p : Site × (Plane × Plane) => (p.2.1 + pv C p.1, p.2.2 + pv C p.1)
  have hinj : Set.InjOn g (↑(D ×ˢ T) : Set (Site × (Plane × Plane))) := by
    rintro ⟨s, p⟩ hp ⟨s', p'⟩ hp' e
    obtain ⟨i, hi⟩ := (hT p (Finset.mem_product.mp hp).2).1
    obtain ⟨j, hj⟩ := (hT p' (Finset.mem_product.mp hp').2).1
    have e1 : p.1 + pv C s = p'.1 + pv C s' := congrArg Prod.fst e
    have e2 : p.2 + pv C s = p'.2 + pv C s' := congrArg Prod.snd e
    have es : s = s' := congrArg Prod.snd (Gen.pY_injective C (a₁ := (i,s)) (a₂ := (j,s'))
      (by unfold pY; dsimp only; rw [hi, hj, e1]))
    subst s'
    exact Prod.ext rfl (Prod.ext (add_right_cancel e1) (add_right_cancel e2))
  have hmem : ∀ i s, s ∈ block M → C.pts i + pv C s ∈ range (blkConf C M) := by
    intro i s hs
    have hp : (i,s) ∈ blk C M := Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩
    exact ⟨(blk C M).equivFin ⟨_, hp⟩, by unfold blkConf; rw [Equiv.symm_apply_apply]; rfl⟩
  have h1 := cfg_pairs (hcfg M) ((D ×ˢ T).image g) (by
    intro q hq
    obtain ⟨⟨s,p⟩, hsp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hs,hp⟩ := Finset.mem_product.mp hsp
    obtain ⟨⟨i, hi⟩, -, he⟩ := hT p hp
    let t : T := ⟨p,hp⟩
    have hd : supN (f t).2 ≤ k := Finset.le_sup (f := fun p => supN (f p).2) (Finset.mem_attach _ t)
    change centralPair _ _ (p.1 + pv C s, p.2 + pv C s)
    simp only [D, Finset.mem_product, Finset.mem_Ico] at hs
    refine ⟨?_, ?_, fun e => he (add_right_cancel e)⟩
    · rw [← hi]; exact hmem i s (by simp only [block, Finset.mem_product, Finset.mem_Ico]; omega)
    · have he' : p.2 + pv C s = C.pts (f t).1 + pv C ((f t).2 + s) := by
        rw [Gen.pv_add, ← add_assoc, ← show pY C (f t) = p.2 from hf t]; rfl
      rw [he']
      apply hmem
      simp only [supN, max_le_iff] at hd
      simp only [block, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
      omega)
  rw [Finset.sum_image hinj, Finset.sum_product] at h1
  simp only [g, add_sub_add_right_eq_sub, Finset.sum_const, nsmul_eq_mul, hc] at h1
  exact h1

lemma torus_pairs (hn : 2 < n) (hm : n < m) (P : SPair m n (Gen.spacing m n))
    (hP : P.K.k 0 = 0) (C : PeriodicConfig) (T : Finset (Plane × Plane))
    (hT : ∀ p ∈ T, centralPair (range C.pts) (range (pY C)) p) :
    ∑ p ∈ T, P.w (p.1 - p.2) ≤ 2 * (C.n * (Gen.perEnergy m n C - Gen.e m n)) := by
  obtain ⟨c, -, hcfg⟩ := Low.isCfg_free hn hm P hP
  obtain ⟨k, hk⟩ := block_pairs C P T hT fun M => hcfg _ _ (Gen.blkConf_injective C M)
  let X := ∑ p ∈ T, P.w (p.1 - p.2)
  let B := C.n * (Gen.perEnergy m n C - Gen.e m n)
  have h1 := (((tendsto_one_div_atTop_nhds_zero_nat.const_mul
    (2 * (k : ℝ))).const_sub 1).pow 2).mul_const X
  have h2 := (((Gen.bdT_tendsto C hn hm).div_const 2).const_add B).const_mul 2
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h4 := (hk M (by omega)).trans (mul_le_mul_of_nonneg_left (Gen.blk_excess_le C hn hm M)
      (by norm_num))
    rw [show (1 - 2 * (k : ℝ) * (1 / M)) ^ 2 * X =
      ((M : ℝ) - 2 * k) ^ 2 * X / M ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    exact h4.trans (le_of_eq (by unfold B; field_simp)))
  simpa [X, B] using h3

lemma config_from_lift (hn : 2 < n) (hm : n < m) {N : ℕ} (hN : 1 ≤ N)
    {b₁ b₂ : Site} (hd : Low.dt b₁ b₂ ≠ 0) {x : Fin N → Plane}
    (hx : Function.Injective (lift m n b₁ b₂ x)) :
    ∃ C : PeriodicConfig, range C.pts = range x ∧
      range (pY C) = range (lift m n b₁ b₂ x) ∧
      C.n * (Gen.perEnergy m n C - Gen.e m n) = perE m n b₁ b₂ x - N * Gen.e m n := by
  have ha := Gen.spacing_pos hn hm
  let a := Gen.spacing m n
  let B := basisOfLinearIndependentOfCardEqFinrank (independent ha hd) (by simp)
  have hB : ⇑B = ![triPoint a b₁, triPoint a b₂] :=
    coe_basisOfLinearIndependentOfCardEqFinrank (independent ha hd) _
  have hi : ∀ i j, x i - x j ∈ Submodule.span ℤ (range B) → i = j := by
    intro i j hij
    obtain ⟨s, hs⟩ := (Gen.mem_lattice_pv
      ⟨B, 1, one_pos, fun _ => 0, fun i j _ => Subsingleton.elim i j⟩ _).mp hij
    change (s.1 : ℝ) • B 0 + (s.2 : ℝ) • B 1 = x i - x j at hs
    rw [hB] at hs
    have e : triPoint a (Local.perShift b₁ b₂ s) = x i - x j := by
      rw [Local.perShift, Low.tri_comb]; exact hs
    refine congrArg Prod.fst (hx (a₁ := (i,0)) (a₂ := (j,s)) ?_)
    rw [lift, lift, Local.perShift_zero, Low.triPoint_zero', add_zero, e, add_sub_cancel]
  let C : PeriodicConfig := ⟨B, N, hN, x, hi⟩
  have hy : pY C = lift m n b₁ b₂ x := by
    funext q
    change x q.1 + ((q.2.1 : ℝ) • B 0 + (q.2.2 : ℝ) • B 1) = _
    rw [hB, lift, Local.perShift, Low.tri_comb]; rfl
  refine ⟨C, rfl, congrArg range hy, ?_⟩
  rw [mul_sub, Gen.perEnergy_eq, perE_all hn hm, ← mul_assoc,
    show (C.n : ℝ) * (2 * (C.n : ℝ))⁻¹ = 1 / 2 by
      have : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
      field_simp]
  refine congrArg (· - (N : ℝ) * Gen.e m n) (congrArg (1 / 2 * ·) ?_)
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun q => ?_
  rw [norm_sub_rev, ← hy]
  change Gen.Uz m n (pY C q - C.pts i) = Gen.V m n ‖pY C q - C.pts i‖
  by_cases h0 : pY C q - C.pts i = 0
  · rw [h0, Gen.Uz_zero, Low.V_zero hn hm]
  exact Gen.Uz_ne _ _ h0

end LJ.Exp.Finite
