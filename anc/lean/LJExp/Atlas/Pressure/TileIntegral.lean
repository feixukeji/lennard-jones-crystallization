import LJExp.Atlas.Tile
import LJExp.Atlas.Pressure.Summation

/-! # An integrable majorant for a full dyadic square

The same function of the mass bounds the unweighted sum for every chart
of a given size. Small squares use the one-coordinate coupling. Larger
squares use the coupling on a box of radius 32 times the tile side.
-/

open Filter MeasureTheory Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration

namespace Pressure

lemma tileGap_eq {I J : Type} [Fintype J]
    (T : (J → Plane) →L[ℝ] (I → Plane)) {M : ℕ} [NeZero M]
    {F : (J → Plane) → ℝ} (H : (Tor M → Plane) → ℝ) {t B : ℝ}
    (h : Pinned.Moments (Euclidean.potential F t) B) (i : I) :
    tileGap T F H t i = siteError T F H t i := by
  exact congrArg (· - Euclidean.trace H t/(M:ℝ)^2) (sample_integral h
    (MeasurePreserving.id (Euclidean.prob (Euclidean.potential F t)))
    (fun x => ‖T x i‖^2) (by fun_prop))

end Pressure

open Pressure

set_option maxHeartbeats 1200000 in
theorem square_integral {m n tp : ℝ} {χ : ℝ → ℝ}
    (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C R q₀ : ℝ, 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      ∃ D : ℕ, 100 ≤ D ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      (∀ i j, ‖y i-y j‖ ≤ M*aLJ) → (∃ i, K i) →
      ∀ (s : Labels.Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
        (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Labels.Locked K (T x)) →
        let F := model m n χ κ β (ell m n t) M s T
        let H := Kper m n χ κ β (ell m n t) M
        let u := mass M/2
        ∀ (z : Labels.Flag I) (k : ℕ),
        D*2^k ≤ M → deep K y z.1 (D*(2:ℝ)^k) →
        ∃ g : ℝ → ℝ,
          (∀ t, u ≤ t → ∑ a ∈ Pressure.tile 0 (2^k), tileGap T F H t (Gap.move s a z).1 ≤ g t) ∧
          ∀ x, u ≤ x → IntervalIntegrable g volume u x ∧ (∫ t in u..x, g t) ≤ C := by
  obtain ⟨k₀,η,c,B,_,_,P,C,σ,R,q₀,N₀,hk,h₈,hη,hη',hc,hc',hB,_,_,hP,hC,hσ,
    hR,hq,hq',h⟩ := wide_coupling hn hm hχ htp
  obtain ⟨D,hD,hloss⟩ := all_loss hn
  let δ := min 1 σ/4
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : 4*δ ≤ 1 := by unfold δ; linarith [min_le_left (1:ℝ) σ]
  have h₂ : 4*δ ≤ σ := by unfold δ; linarith [min_le_right (1:ℝ) σ]
  have hA := baseCost_pos N₀ hc B D
  have hU := traceCost_pos hδ hc hP hC
  refine ⟨k₀,η,hk,hη,hη',fun κ hκ hκ' =>
    ⟨_,R,q₀,scaleCost_pos hA hU hδ,hR,hq,hq',10000,by decide,?_⟩⟩
  filter_upwards [h] with M hM
  intro inst β t hb ht I J instI instJ y K q hp hq₁ hs _ _ s e T he hT hl F H u z k hsize hz
  have hu := half_pos (mass_pos M)
  refine ⟨charge (baseCost N₀ c B D) (traceCost δ c P C) δ k,?_,
    fun _ hx => charge_integral hA hU hδ hu hx k⟩
  intro r hr
  have hr' := hu.trans_le hr
  obtain ⟨hw,nf,nh,gx,gy,_,hmodels⟩ := hM hκ hκ' hb ht hp hq₁ hs s e T he hT hl
  obtain ⟨sf,sh,pf,ph,heq,hcouple⟩ := hmodels r hr'
  have hsite := tor_site ph heq
  have hℓ := ell_pos hn hm (by linarith [ht.1] : 0 < t)
  have hk₈ := hκ'.trans h₈
  have hR' : 0 ≤ R := by linarith
  have nF : ∀ v, 0 ≤ F v := fun v => (nf v).1
  have nH : ∀ v, 0 ≤ H v := fun v => (nh v).1
  let d := (2:ℕ)^k
  have hd : 1 ≤ d := Nat.one_le_pow _ _ (by decide)
  have hd' : (2:ℝ)^k = d := by unfold d; push_cast; rfl
  have eg (i) : tileGap T F H r i = siteError T F H r i := tileGap_eq T H pf i
  simp only [eg]
  rw [charge,hd']
  have hbase := profile_pos (1/2) hr'
  have hprof := profile_pos δ (by positivity : 0 < r*(d:ℝ)^2)
  by_cases hsmall : d ≤ N₀
  · have hsing := single_trace s e T he hT hl hs (hq₁.trans hq') hR' hχ hκ hk₈ hb hℓ hB hD
      (hloss M) hw hr' hc hc' rfl rfl nF nH sf sh pf ph gx gy (hsite 0)
    have hcost := singleCost_pos hc B D
    refine (all_small s e T he hl ph (hsite 0) (by positivity) hsing z d).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    unfold baseCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show d ≤ N₀+1 by omega)) 2)
        hcost.le) hbase.le
  change 10000*d ≤ M at hsize
  rw [hd'] at hz
  have hdℝ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨μ,hμ,_,hg,hstep⟩ := hcouple z (32*d) (by omega) (by omega)
    (hz.mono (by push_cast; linarith))
  rw [show 32*d/2 = 16*d by omega] at hg
  obtain ⟨hi,hid⟩ := tile_eq s T e he hT hl hμ pf ph hsite z (tile 0 d)
  have hF := (model_smooth m n hχ hκ hk₈ hb hℓ M s T).continuous
  have hH := (Euclidean.torus_contDiff m n hχ hκ hk₈ hb hℓ M).continuous
  have hlocal := block_trace s T hs (hq₁.trans hq') hR' hμ hr' hF nF pf hH nH ph hc hc' gx gy
    (square_extend e he hT hl) hl (rfl : d = 2^k)
    (hz.mono (by push_cast; linarith)) (by omega) (mass_floor hr) hδ h₁ h₂ hP hC hg
    (fun A hA => hstep A d hd (by omega) hA) hi
  rw [hid] at hlocal
  exact hlocal.trans (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring)))

end LJ.Exp.Atlas
