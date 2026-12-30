import LJExp.Finite.Exact.Response

/-! # Signed reference term at expanded spacings

Keep the sign of the occupied area minus the number of free sites.
No density match and no lower bound on the number of mobile sites is
needed. The estimate uses the response of the same finite torus as the
pressure selection.
-/

open Set Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Deformation Atlas Pinned
open LJ.Exp.Comparison (keptArea strainCost)
open LJ.Exp.Vibration (compression weightSum weightSum_nonneg)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp η A B b c : ℝ} {χ : ℝ → ℝ}

lemma positive_dilation (hl : 0 < d.ℓ) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) {P : Fin M → Prop}
    (s : Labels.Stars P p.q (coordinates e)) (hp : ∀ i, ¬anchors e i → ¬P i) :
    dilation s / 6 ≤ (keptArea f d p z - f.l)/2 + 2*strainCost f d p := by
  let Y := f.Y d p
  let K := fixed f.s
  let ν := Faces.select d.ℓ p.q Y
  have hk : K = Labels.border p.τ p.r (Gen.resc d.ℓ (f.X z)) := Labels.Labelled.border_eq hz.2
  have hg : Faces.FansOn d.ℓ p.q Y (Faces.free K) ν :=
    Faces.select_on fun i hi => Faces.free_clean p.ok (hf.atMean hz) i (mem_free.mp hi)
  have h₁ := dilation_upper s (anchors e)
  have ha : keptArea f d p z = Faces.normalized d.ℓ Y (Faces.free K) ν :=
    Faces.trim_eq p.ok (hf.atMean hz) hk
  have hr : Faces.radial aLJ (Gen.resc d.ℓ Y) (Faces.free K) ν = Faces.radial d.ℓ Y (Faces.free K) ν := by
    have := aLJ_pos
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [Labels.resc_norm hl]; field_simp
  rw [radial_original hf hz e s hp,hr] at h₁
  have h₂ := (abs_le.mp (Faces.area_linear hl p.ok.test hg)).1
  have h₃ := Labels.counts (fixed f.s)
  rw [Fintype.card_fin,k_eq] at h₃
  have he : Labels.lCount K = f.l := Nat.add_left_cancel (h₃.trans f.counts.symm)
  have he' : Labels.kCount K = f.k := k_eq _
  rw [Faces.free_card,Faces.fixed_card,he,he',← ha] at h₂
  have h₄ : (Labels.kCount (anchors e):ℝ) ≤ f.k := Nat.cast_le.mpr (Atlas.counts hz e).1
  change _ ≤ _ + 2*((f.k:ℝ)+Labels.strain p.q (Gen.resc d.ℓ Y))
  unfold Faces.radial at h₁
  linarith only [h₁,h₂,h₄,Labels.strain_nonneg p.q (Gen.resc d.ℓ Y),Nat.cast_nonneg (α := ℝ) f.k]

lemma positive_prediction [NeZero j] {L : Atlas.Response} {a : ℝ}
    (hn : 2 < d.n) (hl : 0 < d.ℓ) (ha : d.ℓ ≤ a)
    (hf : f.Facts d p) (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z)
    {P : Fin M → Prop} (s : Labels.Stars P p.q (coordinates e)) (hp : ∀ i, ¬anchors e i → ¬P i)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : Atlas.Expansion (Wz d.m d.n χ κ d.β) d.n d.ℓ A L)
    (hw : Forces (Wz d.m d.n χ κ d.β) d.n d.ℓ B)
    (hm : Moments (Vibration.energy d.m d.n χ κ d.β d.ℓ j) (b * H j))
    (hi : Integrable (compression d.m d.n χ κ d.β d.ℓ)
      (density (Vibration.energy d.m d.n χ κ d.β d.ℓ j)))
    (hs : Atlas.pressure d.m d.n χ κ d.β d.ℓ j ∈ Icc 0 c) :
    prediction s d.m d.n χ κ d.β d.ℓ L j ≤
      torusStress d.m d.n χ κ d.β j d.t * (keptArea f d p z - f.l) +
      referenceCost A B a d.n b c * strainCost f d p * H j := by
  let S := strainCost f d p
  let σ := Atlas.pressure d.m d.n χ κ d.β d.ℓ j
  have hσ : 0 ≤ σ := hs.1
  have hS : 0 ≤ S := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  have hd := mul_le_mul_of_nonneg_left (positive_dilation hl hf hz e s hp) hσ
  have h₁ := (abs_le.mp (expected_stress s hp hl hn hA hB hx hw hm hi).2).2
  change prediction s d.m d.n χ κ d.β d.ℓ L j - σ*(dilation s/6) ≤ _ at h₁
  have h₂ : σ*S ≤ c*S*H j := (mul_le_mul_of_nonneg_right hs.2 hS).trans
    (le_mul_of_one_le_right (mul_nonneg hc hS) (H_one j))
  have h₃ : Atlas.budget (anchors e) p.q (coordinates e) ≤ 20000*S := by
    unfold Atlas.budget S
    linarith only [kept_strain hf hz e,Nat.cast_le (α := ℝ) |>.mpr (Atlas.counts hz e).1]
  have hw₀ := weightSum_nonneg d.n
  have hh := zero_le_one.trans (H_one j)
  have := hl.trans_le ha
  have h₄ : (16*A*d.ℓ+8*B)*Atlas.budget (anchors e) p.q (coordinates e)*weightSum d.n*(b*H j)/12 ≤
      (16*A*a+8*B)*(20000*S)*weightSum d.n*(b*H j)/12 := by
    have := budget_nn (anchors e) p.q (coordinates e)
    gcongr
  have h₅ : 0 ≤ (16*A*a+8*B)*weightSum d.n*b*S*H j := by positivity
  change _ ≤ σ/2*_ + referenceCost A B a d.n b c * S * H j
  unfold referenceCost
  unfold S at *
  linarith only [h₁,h₂,h₄,h₅,hd]

theorem expanded_reference (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η C : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < C ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ k → ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j] {β : ℝ}, 0 < β →
    (∀ δ J : ℝ, 0 < δ → δ ≤ η → C ≤ J → admissibleStress δ J (torusStress m n χ κ β j)) ∧
    ∀ t ∈ Icc (1-η) tp, torusStress m n χ κ β j t ∈ Icc 0 C ∧
      ∃ L : Atlas.Response, Atlas.Expansion (Wz m n χ κ β) n (ell m n t) A L ∧
        Forces (Wz m n χ κ β) n (ell m n t) B ∧
      ∀ {u : ℝ} {N M : ℕ} {p : Geometry} {f : Fiber N} {z : f.Space},
        let d := canonical m n β t u
        f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
        ∀ {P : Fin M → Prop} (s : Labels.Stars P p.q (coordinates e)),
        (∀ i, ¬anchors e i → ¬P i) →
        prediction s m n χ κ β d.ℓ L j ≤
          torusStress m n χ κ β j t * (keptArea f d p z-f.l) + D * strainCost f d p * H j := by
  have ha := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨k₁,e₁,c,hk₁,he₁,he₁',hc,h₁⟩ := Vibration.torus_response hn hm hχ htp
  obtain ⟨k₂,e₂,b,_,hk₂,hk₈,he₂,_,hb,_,h₂⟩ := Vibration.torus_strong hn hm hχ htp
  obtain ⟨k₃,e₃,_,_,hk₃,_,he₃,_,hb',_,h₃⟩ := Vibration.torus_coercive hn hm hχ htp
  obtain ⟨k₄,B,hk₄,_,hB,h₄⟩ := Atlas.forces hn hm hχ ha
  let η := min e₁ (min e₂ e₃)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/2 := (min_le_left _ _).trans he₁'
  refine ⟨min (min k₁ k₂) (min k₃ k₄),η,c/2,by positivity,he,he',half_pos hc,?_⟩
  intro κ hk hk'
  simp only [le_min_iff] at hk'
  obtain ⟨A,hA,h₅⟩ := Atlas.expansion hn hm hχ hk (hk'.1.2.trans hk₈) ha
  have ha' := ell_pos hn hm (show 0 < 1-η by linarith)
  refine ⟨A,B,referenceCost A B (ell m n (1-η)) n (factor b) c,hA,hB,
    reference_cost_pos hA hB (factor_pos hb) hc ha' n,?_⟩
  filter_upwards [h₁,h₂,h₃] with j h₆ h₇ h₈
  intro inst β hβ
  have law (t) (ht : t ∈ Icc (1-η) tp) := h₆ hk hk'.1.1 hβ
    (show t ∈ Icc (1-e₁) tp from ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩)
  have bound (t) (ht : t ∈ Icc (1-η) tp) :
      Atlas.pressure m n χ κ β (ell m n t) j ∈ Icc 0 c := by
    obtain ⟨_,_,h,h'⟩ := law t ht
    rwa [h] at h'
  have hs (t) (ht : t ∈ Icc (1-η) tp) : torusStress m n χ κ β j t ∈ Icc 0 (c/2) :=
    ⟨div_nonneg (bound t ht).1 (by norm_num),div_le_div_of_nonneg_right (bound t ht).2 (by norm_num)⟩
  constructor
  · intro δ J _ hδ hJ
    have hd : Icc (1-δ) 1 ⊆ Icc (1-η) tp := Icc_subset_Icc (sub_le_sub_left hδ _) htp.le
    refine ⟨⟨fun s => -(n/2)*Vibration.free m n χ κ β (ell m n s) j,?_⟩,
      fun t ht => ⟨(hs t (hd ht)).1,(hs t (hd ht)).2.trans hJ⟩⟩
    intro t ht
    obtain ⟨_,hd',heq,_⟩ := law t (hd ht)
    exact stress_primitive hn (by linarith [ht.1]) hd' heq
  intro t ht
  have ht₀ : 0 < t := by linarith [ht.1]
  have hl := ell_pos hn hm ht₀
  have hlo := Vibration.ell_lower hn hm ht₀ ht.2
  have hhi := Vibration.ell_lower hn hm (show 0 < 1-η by linarith) ht.1
  have ht' : t ∈ Icc (1-e₂) tp :=
    ⟨(sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) _).trans ht.1,ht.2⟩
  have ht'' : t ∈ Icc (1-e₃) tp :=
    ⟨(sub_le_sub_left ((min_le_right _ _).trans (min_le_right _ _)) _).trans ht.1,ht.2⟩
  have hmo := torus_moments hb (fun x w => (h₇ hk hk'.1.2 hβ ht' x w).1)
    (Vibration.continuous_Kper m n hχ hk (hk'.1.2.trans hk₈) hβ hl j)
    (fun x => (mul_nonneg hb'.le (Vibration.gradSq_nonneg x)).trans (h₈ hk hk'.2.1 hβ ht'' x).1)
  rw [moment_eq] at hmo
  obtain ⟨L,hx⟩ := h₅ hβ hlo
  have hw := h₄ hk hk'.2.2 hβ hlo
  refine ⟨hs t ht,L,hx,hw,?_⟩
  intro u N M p f z d hf hz e P s hp
  exact positive_prediction (d := d) hn hl hhi hf hz e s hp hA.le hB.le (factor_pos hb).le hc.le
    hx hw hmo (law t ht).1 (bound t ht)

end LJ.Exp.Finite.Exact
