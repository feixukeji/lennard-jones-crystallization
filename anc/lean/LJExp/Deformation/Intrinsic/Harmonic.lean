import LJExp.Deformation.Intrinsic.Sums

/-! # Intrinsic harmonic coercivity

On each window use the independent-edge inequality. Averaging the
translations of the window cancels the area term. A summable tail allows
any extra collection of long bonds, even when their transports have
nontrivial holonomy.
-/

open Filter Set Finset Topology
noncomputable section
namespace LJ.Exp.Deformation.Intrinsic
open LJ Vibration
open Labels (Flag Stars)

variable {m n t tp : ℝ}

private lemma local_lower (hn : 2 < n) (hm : n < m) (ht : 1 ≤ t) :
    ∃ c R q₀ : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/50 ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ᶠ t' in 𝓝 t, ∀ {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop} {q r : ℝ},
      R ≤ r → 0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y r) q y) (bonds : Flag I → Finset NZ), (∀ z, cut N ⊆ bonds z) →
      ∀ u, Labels.Locked K u → c * gradient s u ≤ harmonic m n (ell m n t') s bonds u := by
  have ht' := one_pos.trans_le ht
  let a := ell m n t
  have ha : 0 < a := ell_pos hn hm ht'
  obtain ⟨c,hc,h⟩ := Gap.independent_edges hn hm ha (ell_le hn hm ht)
  obtain ⟨N,hN,hform,htail⟩ := ((eventually_ge_atTop 4).and
    (h.and (tail_small hn (4 * sizeQ m n a) hc))).exists
  obtain ⟨b,hb,hform⟩ := hform
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (b * wrap N / c))
  obtain ⟨hM',hw⟩ := max_lt_iff.mp hM
  let inst : NeZero M := ⟨(show 0 < M by exact_mod_cast hM').ne'⟩
  have hw' : b * wrap N ≤ c*M := by rw [div_lt_iff₀ hc] at hw; linarith
  let D := Gap.depth M N
  have hD : 1 ≤ D := by unfold D Gap.depth; omega
  have hD' : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hD₀ := zero_lt_one.trans_le hD'
  let q₀ := min (1/50) (1/(32*(D:ℝ)^2))
  refine ⟨3*c,4*D,q₀,by positivity,by linarith,by unfold q₀; positivity,
    min_le_left _ _,N,hN,?_⟩
  filter_upwards [variation_small hn hm ht' hc] with t' hvar
  intro I instI y K q r hR hq hq' hs s bonds hinc u hu
  have hq₁ : q ≤ 1/(32*(D:ℝ)^2) := hq'.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hq₁
  have hd : 16*q*(D:ℝ)^2 ≤ 1/2 := by linarith only [hq₁]
  let Z := ∑ i : Tor M, ∑ z, Gap.cost N (window s u z) i
  let f := harmonic m n a s (fun _ => cut N) u
  let G := gradient s u
  have hg : 0 ≤ G := gradient_nn s u
  have h₁ : 0 ≤ (M:ℝ)^2 * (f - 6*c*G) + b*Z := by
    have hsum := sum_nonneg (s := univ) fun z => fun _ => hform M (window s u z)
    rw [sum_comm] at hsum
    simp only [sum_add_distrib,← mul_sum,sum_augmented (M := M) (N := N) hR hq hd hs hu,
      sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow] at hsum
    exact hsum
  have h₂ : Z ≤ wrap N * M * G := window_cost hR hq hd hs hu
  have h₃ : 5*c*G ≤ f := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM')
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb.le,
      mul_le_mul_of_nonneg_right hw' (mul_nonneg hM'.le hg)]
  have h₄ : - (c*G) ≤ harmonic m n a s bonds u - f :=
    (abs_le.mp ((harmonic_tail hn hm ha s bonds hinc u).trans
      (mul_le_mul_of_nonneg_right htail hg))).1
  have h₅ : -(c*G) ≤ harmonic m n (ell m n t') s bonds u - harmonic m n a s bonds u :=
    (abs_le.mp ((harmonic_variation hn hm (ell_pos hn hm hvar.1) ha s bonds u).trans
      (mul_le_mul_of_nonneg_right hvar.2.le hg))).1
  change 3*c*G ≤ _
  linarith only [h₃,h₄,h₅]

private lemma cut_mono {M N : ℕ} (h : M ≤ N) : cut M ⊆ cut N :=
  fun _ hv => mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))

theorem harmonic_lower (hn : 2 < n) (hm : n < m) (tp : ℝ) :
    ∃ c R q₀ : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/50 ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ t ∈ Set.Icc 1 tp, ∀ {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop} {q r : ℝ},
      R ≤ r → 0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y r) q y) (bonds : Flag I → Finset NZ), (∀ z, cut N ⊆ bonds z) →
      ∀ u, Labels.Locked K u → c * gradient s u ≤ harmonic m n (ell m n t) s bonds u := by
  let P := fun S : Set ℝ =>
    ∃ c R q₀ : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/50 ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ t ∈ S, ∀ {I : Type} [Fintype I] {y : I → Plane} {K : I → Prop} {q r : ℝ},
      R ≤ r → 0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y r) q y) (bonds : Flag I → Finset NZ), (∀ z, cut N ⊆ bonds z) →
      ∀ u, Labels.Locked K u → c * gradient s u ≤ harmonic m n (ell m n t) s bonds u
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,4,1/50,one_pos,le_rfl,by norm_num,le_rfl,4,le_rfl,fun _ h => False.elim h⟩
  · rintro S T hst ⟨c,R,q,hc,hR,hq,hq',N,hN,h⟩
    exact ⟨c,R,q,hc,hR,hq,hq',N,hN,fun t ht => h t (hst ht)⟩
  · rintro S T ⟨c,R,q,hc,hR,hq,hq',N,hN,h⟩ ⟨d,L,p,hd,-,hp,-,M,-,g⟩
    refine ⟨min c d,max R L,min q p,lt_min hc hd,hR.trans (le_max_left _ _),
      lt_min hq hp,(min_le_left _ _).trans hq',max N M,hN.trans (le_max_left _ _),?_⟩
    intro t ht I inst y K q' r hr hq₀ hq₁ hs s bonds hb u hu
    rcases ht with ht|ht
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (gradient_nn s u)).trans
        (h t ht ((le_max_left _ _).trans hr) hq₀ (hq₁.trans (min_le_left _ _)) hs s bonds ?_ u hu)
      exact fun z => (cut_mono (le_max_left N M)).trans (hb z)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (gradient_nn s u)).trans
        (g t ht ((le_max_right _ _).trans hr) hq₀ (hq₁.trans (min_le_right _ _)) hs s bonds ?_ u hu)
      exact fun z => (cut_mono (le_max_right N M)).trans (hb z)
  · intro t ht
    obtain ⟨c,R,q,hc,hR,hq,hq',N,hN,h⟩ := local_lower hn hm ht.1
    exact ⟨_,mem_nhdsWithin_of_mem_nhds h,c,R,q,hc,hR,hq,hq',N,hN,fun _ he => he⟩

end LJ.Exp.Deformation.Intrinsic
