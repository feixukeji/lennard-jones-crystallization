import LJExp.Atlas.Replacement.Laws
import LJExp.Atlas.Pressure.Main

/-! # Uniform replacement by periodic expectations -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration Dictionary
open Labels (Stars Flag)
open LJ.Exp.Euclidean (prob potential value)

variable {m n tp : ℝ} {χ : ℝ → ℝ}

lemma shrink_model {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
    {q r R : ℝ} (s : Stars (far K y r) q y) (hr : R ≤ r)
    (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (M : ℕ) (T : (J → Plane) →L[ℝ] (I → Plane)) :
    model m n χ κ β ℓ M (shrink s hr) T = model m n χ κ β ℓ M s T :=
  funext fun _ => shrink_energy ..

lemma shrink_field {I : Type} {K : I → Prop} {y : I → Plane} {q r R : ℝ}
    (s : Stars (far K y r) q y) (hr : R ≤ r) (z : Flag I) (u : I → Plane) :
    Pressure.field (shrink s hr) z u = Pressure.field s z u := by
  funext a; rw [Pressure.field,Pressure.field,shrink_move]

set_option maxHeartbeats 1400000 in
theorem replace_work (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η R q₀ : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      ∀ A B : ℝ, 0 < A → 0 < B → ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      t ∈ Icc (1-η) tp →
      let ℓ := ell m n t
      let W := Wz m n χ κ β
      ∀ L : Response, Expansion W n ℓ A L → Forces W n ℓ B →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q r : ℝ},
      0 < q → q ≤ q₀ → R ≤ r → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      (∀ i j, length y i j ≤ M) → (∃ i, K i) →
      ∀ (s : Stars (far K y r) q y) (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane)),
        (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Labels.Locked K (T x)) →
        let F := model m n χ κ β ℓ M s T;
        -(∫ x, first s W ℓ L M (pulled T x) ∂prob (potential F (Vibration.mass M/2))) -
          prediction s m n χ κ β ℓ L M ≤
          J₀*(Labels.kCount K+Labels.strain q y)*Pinned.H M := by
  obtain ⟨k₁,η₁,b,_,_,_,D,_,_,R,q₀,_,hk₁,he,hη₁,hη₁',hb,_,_,_,_,hD,_,_,
    hR,hq,hq',h₁⟩ := Pressure.wide_coupling hn hm hχ htp
  obtain ⟨k₂,η₂,c,C,hk₂,hη₂,_,hc,hC,h₂⟩ := Replacement.torus_input hn hm hχ htp
  let η := min η₁ η₂
  have hη : η ≤ 1/2 := (min_le_left _ _).trans hη₁'
  have ha := ell_pos hn hm (show 0 < 1-η by linarith)
  refine ⟨min k₁ k₂,η,R,q₀,lt_min hk₁ hk₂,lt_min hη₁ hη₂,hη,hR,hq,hq',?_⟩
  intro A B hA hB
  let J₀ := Replacement.estimate 640 n (ell m n (1-η)) A B c
    (max C (Replacement.pointPrice b)) D / 12
  have hJ : 0 ≤ J₀ := div_nonneg (Replacement.estimate_nn ha hA.le hB.le hc
    (hC.le.trans (le_max_left _ _)) hD.le _ _) (by norm_num)
  refine ⟨J₀+1,by positivity,?_⟩
  filter_upwards [h₁,h₂] with M h₁ h₂
  intro inst κ β t hk hk' hβ ht ℓ W L hx hf I J instI instJ y K q r hq₁ hq₂ hr hs hd pin s e T hK hT hlock F
  have ht₁ : t ∈ Icc (1-η₁) tp :=
    ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-η₂) tp :=
    ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  have hk₁' := hk'.trans (min_le_left _ _)
  have hl := ell_pos hn hm (show 0 < t by linarith [ht.1])
  obtain ⟨hmo,sh,gh,htor,hz⟩ := h₂ hk (hk'.trans (min_le_right _ _)) hβ ht₂
  obtain ⟨_,nf,_,gf,_,_,hu⟩ := h₁ hk hk₁' hβ ht₁ hq₁ hq₂ hs (shrink s hr) e T hK hT hlock
  simp only [shrink_model,shrink_gradient] at nf gf hu
  obtain ⟨sf,_,_,_,_,hlocal⟩ := hu _ (half_pos (mass_pos M))
  have cf := (model_smooth s T m n hχ hk (hk₁'.trans he) hβ hl M).continuous
  have hh := zero_le_one.trans (Pinned.H_one M)
  have hS := Labels.strain_nonneg q y
  refine le_trans (b := J₀*(Labels.kCount K+Labels.strain q y)*Pinned.H M) ?_
    (by gcongr; linarith)
  refine Replacement.graph_error s hn hl (ell_lower hn hm (by linarith : 0 < 1-η) ht.1)
    hA.le hB.le hb hD.le hx hf hs (hq₂.trans hq') (by linarith)
    pin hd hlock cf (fun x => (nf x).1) gf sf hc hC hmo sh gh htor hz ?_
  intro z j hj hj' hz'
  obtain ⟨μ,hμ,_,hg,_⟩ := hlocal z (2*j) (by omega) (by omega)
    (hz'.mono (by push_cast; linarith [show 1 ≤ (j:ℝ) by exact_mod_cast hj]))
  rw [show 2*j/2 = j by omega] at hg
  refine ⟨μ,hμ,?_⟩
  simp_rw [← shrink_field s hr]
  exact hg

end LJ.Exp.Atlas
