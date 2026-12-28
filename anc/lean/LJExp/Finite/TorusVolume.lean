import LJExp.Finite.TorusBonds

/-!
# A uniform upper bound for the periodic integral at general exponents

The loss from a component without exit is bounded by `2 log β` per
configuration. It is independent of the number of particles.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp.Finite

open Low (Site)
open LowStatement (torusEnergy)
open Local (perGrp lifted ePer perShift pts Lab Lb kap1 K1c)

variable {N : ℕ} {m n a β A u : ℝ} {b₁ b₂ : Site}

noncomputable def perCost (m n : ℝ) (b₁ b₂ : Site) {N : ℕ} (x : Fin N → Plane) :=
  perE m n b₁ b₂ (physical (Gen.spacing m n) ∘ x) - N * Gen.e m n

lemma periodic_control (hn : 2 < n) (hm : n < m) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {b₁ b₂ : Site}, Low.dt b₁ b₂ ≠ 0 →
      ∀ x : Fin N → Plane, Function.Injective (lifted b₁ b₂ x) →
        VolBounds (perGrp b₁ b₂) ∅ x (A * perCost m n b₁ b₂ x) := by
  classical
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨P, hP, -⟩ := Low.exists_good hn hm ha le_rfl
  obtain ⟨c, hc, hq⟩ := P.quad
  obtain ⟨B, hB, h⟩ := static_periodic hn hm (τ := 1 / 50) (by norm_num) le_rfl
  let A := max 1 (max (2 * kap1 / c) (B / K1c))
  have hA : 2 * kap1 / c ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B ≤ K1c * A := by
    rw [mul_comm, ← div_le_iff₀ (show 0 < K1c by unfold K1c; norm_num)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, le_max_left _ _, ?_⟩
  intro N hN b₁ b₂ hd x hx
  let y := physical a ∘ x
  have he : lift m n b₁ b₂ y = physical a ∘ lifted b₁ b₂ x := by
    funext p
    change physical a (x p.1) + triPoint a (perShift b₁ b₂ p.2) =
      physical a (x p.1 + triPoint aLJ (perShift b₁ b₂ p.2))
    rw [← phys_lattice a, physical, physical, physical, smul_add]
  have hi : Function.Injective (lift m n b₁ b₂ y) := by
    rw [he]; exact (physical_inj ha).comp hx
  obtain ⟨C, hC, hY, hE⟩ := config_from_lift hn hm hN hd hi
  have hbij := Local.ePer_bijective (N := N) hd
  let z := pts (perGrp b₁ b₂) ∅ x
  have hz : Function.Injective z := by
    intro i j hij
    obtain ⟨i, rfl⟩ := hbij.2 i
    obtain ⟨j, rfl⟩ := hbij.2 j
    exact congrArg (ePer b₁ b₂) (hx hij)
  have hr : range (physical a ∘ z) = range (Gen.pY C) := by
    rw [hY, he, ← hbij.2.range_comp (physical a ∘ z)]
    rfl
  have he' : perCost m n b₁ b₂ x = C.n * (Gen.perEnergy m n C - Gen.e m n) := hE.symm
  have hδ : 0 ≤ perCost m n b₁ b₂ x := by
    rw [he']
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Gen.perEnergy_ge C hn hm))
  refine bounds_of_pairs P ha hc hA hB' hδ hq hz ?_ ?_
  · intro T hT
    rw [he']
    exact torus_pairs hn hm P (hP rfl) C T (by rw [hC, ← hr]; exact hT)
  intro T hT
  rw [he']
  have hci : Function.Injective C.pts := fun i j e => C.incongruent i j (by
    rw [e, sub_self]; exact zero_mem _)
  have hsub : ∀ p ∈ T, p ∈ range C.pts := by rw [hC]; exact fun p hp => (hT p hp).1
  have hcard : (T.preimage C.pts hci.injOn).card = T.card := by
    rw [Finset.card_preimage, Finset.filter_true_of_mem hsub]
  rw [← hcard]
  exact h C _ fun i hi' => by rw [← hr]; exact (hT _ (Finset.mem_preimage.mp hi')).2

lemma perCost_meas (hn : 2 < n) (hm : n < m) (hd : Low.dt b₁ b₂ ≠ 0) :
    Measurable (perCost m n b₁ b₂ (N := N)) := by
  have he : perE m n b₁ b₂ (N := N) =
      torusEnergy m n (Gen.spacing m n) (periods b₁ b₂) := funext (perE_torus hn hm hd)
  unfold perCost
  simp only [he]
  exact ((Low.measurable_torus hn hm (Gen.spacing_pos hn hm) _).comp (phys_measurable _)).sub_const _

lemma perCost_shift (hn : 2 < n) (hm : n < m) (hd : Low.dt b₁ b₂ ≠ 0)
    (x : Fin N → Plane) (g : Fin N → Site) :
    perCost m n b₁ b₂ (x + fun i => Local.lv b₁ b₂ (g i)) = perCost m n b₁ b₂ x := by
  let γ := fun i => (⟨perShift b₁ b₂ (g i), mem_periods.mpr ⟨_, rfl⟩⟩ : periods b₁ b₂)
  let a := Gen.spacing m n
  have e : physical a ∘ (x + fun i => Local.lv b₁ b₂ (g i)) =
      fun i => (physical a ∘ x) i + triPoint a (γ i).1 := by
    funext i
    change physical a (x i + triPoint aLJ (γ i).1) = physical a (x i) + triPoint a (γ i).1
    rw [← phys_lattice a, physical, physical, physical, smul_add]
  rw [perCost, perCost, perE_torus hn hm hd, perE_torus hn hm hd, e, Low.torus_shift]

lemma rescaled_perDom (ha : 0 < Gen.spacing m n) :
    rescaledBox (Gen.spacing m n) (perDom m n b₁ b₂) = Local.perCell b₁ b₂ := by
  let a := Gen.spacing m n
  have he (s t : ℝ) : physical a (s • triPoint aLJ b₁ + t • triPoint aLJ b₂) =
      s • triPoint a b₁ + t • triPoint a b₂ := by
    rw [← phys_lattice a b₁, ← phys_lattice a b₂]
    unfold physical
    module
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨s, t, hs, ht, physical_inj ha (h.trans (he s t).symm)⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s, t, hs, ht, he _ _⟩

private lemma periodic_raw (hn : 2 < n) (hm : n < m)
    (hN : 1 ≤ N) (hdet : (Low.dt b₁ b₂).natAbs = N) (hu : 2e10 ≤ u)
    (h : ∀ x : Fin N → Plane, Function.Injective (lifted b₁ b₂ x) →
      VolBounds (perGrp b₁ b₂) ∅ x (A * perCost m n b₁ b₂ x)) :
    raw u (rescaledBox (Gen.spacing m n) (perDom m n b₁ b₂))
        (fun x : Fin N → Plane => A * perCost m n b₁ b₂ x) ≤
      ENNReal.ofReal (((4 * (2 * 49 ^ 6 * 1.545 / 2)) * N / u) ^ N *
        (1.5 * u ^ (3 / 2 : ℝ))) := by
  have hd : Low.dt b₁ b₂ ≠ 0 := by omega
  obtain ⟨reps, hreps⟩ := Local.exists_reps hN hdet
  obtain ⟨hcell, hrep⟩ := Local.perCell_unique hd
  let d := fun x : Fin N → Plane => A * perCost m n b₁ b₂ x
  have hm' : Measurable d := (perCost_meas hn hm hd).const_mul _
  have hF : Measurable (fun x => ENNReal.ofReal (Real.exp (-u * d x))) :=
    (hm'.const_mul _).exp.ennreal_ofReal
  rw [rescaled_perDom (Gen.spacing_pos hn hm)]
  have hdom := Local.lintegral_domain _ _ hcell (Local.measurableSet_repDom reps) hrep
    (Local.repDom_unique hreps) _ hF (fun x g => by unfold d; rw [perCost_shift hn hm hd])
  refine hdom.le.trans ?_
  obtain ⟨D⟩ := LJ.exists_localData
  let sys : Local.VolSetup N :=
    { Local.perSetup D hd reps with
      δ := d
      δ_meas := hm'
      v1 := fun x hx _ => (h x hx).bonds
      v2 := fun x hx _ => (h x hx).bad }
  refine (sys.volume_le hu).trans (ENNReal.ofReal_le_ofReal ?_)
  change (((Local.perM reps).card : ℝ) *
    (2 * (49 + ((0 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * u)))) ^ N * _ ^ 1 ≤ _
  rw [Nat.cast_zero, add_zero, pow_one]
  have hu0 : 0 < u := by norm_num at hu; linarith
  have hc : ((Local.perM reps).card : ℝ) ≤ 4 * N := by exact_mod_cast Local.perM_card reps
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N) (by positivity)
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

theorem periodic_upper (hn : 2 < n) (hm : n < m) :
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ N : ℕ, 1 ≤ N → ∀ b₁ b₂ : Site, (Low.dt b₁ b₂).natAbs = N →
      Low.LZ (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂) (N * Gen.e m n) (β / 2) ≤
        N * (C - Real.log β) + 2 * Real.log β := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  have ha' := aLJ_pos
  obtain ⟨A, hA, h⟩ := periodic_control hn hm
  have ha0 := zero_lt_one.trans_le hA
  let B : ℝ := 4 * (2 * 49 ^ 6 * 1.545 / 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(a / aLJ) ^ 2 * B * (2 * A) + 2, max 1 (2e10 * (2 * A)),
    by positivity, le_max_left _ _, fun β hβ N hN b₁ b₂ hdet => ?_⟩
  have hd : Low.dt b₁ b₂ ≠ 0 := by omega
  have hb := (le_max_left _ _).trans hβ
  have hb0 : 0 < β := by linarith
  let Γ := periods b₁ b₂
  have hi : Γ.index = N := (periods_index hd).trans hdet
  have hΓ : Γ.index ≠ 0 := by omega
  have he : Low.Ens (perDom m n b₁ b₂) (N := N) (perE m n b₁ b₂) (N * Gen.e m n) := by
    obtain ⟨S, hS⟩ := Low.exists_reps_any Γ hΓ
    rw [← hi, show perE m n b₁ b₂ (N := Γ.index) = torusEnergy m n a Γ from
      funext (perE_torus hn hm hd)]
    exact Low.torus_ens hn hm ha hΓ hS (per_cell ha hd) _
  let d := fun x : Fin N → Plane => A * perCost m n b₁ b₂ x
  have hcomp : ∀ᵐ x : Fin N → Plane, d (Gen.resc a x) ≤ A * (perE m n b₁ b₂ x - N * Gen.e m n) := by
    refine ae_of_all _ fun x => ?_
    have e : physical a ∘ Gen.resc a x = x := funext (physical_resc ha x)
    unfold d perCost; rw [e]
  refine (lz_upper he hb0 ha0 hB ha le_rfl (L := 1 + 2 * Real.log β) hcomp ?_).trans ?_
  · have hu := half_scale ha0 ((le_max_right _ _).trans hβ)
    refine (periodic_raw hn hm hN hdet hu (h hN hd)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hu' : β / (2 * A) ≤ β := div_le_self hb0.le (by linarith)
    have hp : (β / (2 * A)) ^ (3 / 2 : ℝ) ≤ β ^ 2 := by
      rw [← Real.rpow_natCast β 2]
      exact (Real.rpow_le_rpow (by positivity) hu' (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans
        (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))
    rw [Real.exp_add, show 2 * Real.log β = ((2 : ℕ) : ℝ) * Real.log β by norm_num,
      Real.exp_nat_mul, Real.exp_log hb0]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 1]) hp (by positivity) (Real.exp_pos _).le
  · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

end LJ.Exp.Finite
