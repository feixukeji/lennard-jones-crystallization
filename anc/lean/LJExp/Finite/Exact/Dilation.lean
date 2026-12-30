import LJExp.Finite.Exact.PowerSum

/-! # The lower bound on the average dilation in terms of free area -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Atlas Deformation Deformation.Gap
open Labels (Stars Flag)

variable {p q ℓ : ℝ} {I : Type} [Fintype I] {y Y : I → Plane} {K : I → Prop}

private lemma norm_linear (z : ℂ) : ‖z‖-1 ≤ (z-1).re + ‖z-1‖^2 := by
  have h : ‖z-1‖^2 = ‖z‖^2 - 2*z.re + 1 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]; ring
  rw [Complex.sub_re,Complex.one_re]
  linarith [sq_nonneg (‖z‖-1),sq_nonneg ‖z-1‖]

lemma radial_le (s : Stars K q y) :
    Faces.radial aLJ y (Faces.free K) (Labels.nb s.f) ≤
      dilation s + budget K q y/4 + 6*Labels.kCount K := by
  let V := fun z => vector s z (roll s 0 z)
  let g := fun i => ∑ k : Fin 6, (‖V (i,k)‖-1)
  have h (z) : ‖V z‖-1 ≤ (edgeError s 0 z).re + ‖edgeError s 0 z‖^2 := by
    simpa only [edgeError,root_zero,V] using norm_linear (V z)
  have h₁ := sum_le_sum (s := univ) fun z _ => h z
  rw [sum_add_distrib,← Complex.re_sum,edge_sum,root_zero,one_mul,Complex.ofReal_re,
    Fintype.sum_prod_type] at h₁
  have h₂ : ∑ i, g i ≤ dilation s + budget K q y/4 :=
    h₁.trans (add_le_add le_rfl (edges_sq s (K := K) (fun _ => id) _))
  have h₃ : ∑ i ∈ (Faces.free K)ᶜ, (-6:ℝ) ≤ ∑ i ∈ (Faces.free K)ᶜ, g i := by
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₅ := sum_nonneg (s := univ) fun k _ => norm_nonneg (V (i,k))
    push_cast; linarith
  rw [sum_const,Faces.fixed_card,nsmul_eq_mul] at h₃
  have h₄ : Faces.radial aLJ y (Faces.free K) (Labels.nb s.f) = ∑ i ∈ Faces.free K, g i := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    unfold V
    rw [vector_norm,length,show (roll s 0 (i,k)).1 = Labels.nb s.f i k by
      rw [← show dest s (i,k) 0 = (roll s 0 (i,k)).1 from rfl,dest_nb,add_zero]]
  rw [h₄]
  linarith only [h₂,h₃,sum_add_sum_compl (Faces.free K) g]

lemma area_dilation (hl : 0 < ℓ) (s : Stars K q (Gen.resc ℓ Y)) :
    3*(Faces.freeArea ℓ q K Y - Fintype.card I) ≤
      dilation s + budget K q (Gen.resc ℓ Y) := by
  have hg : Faces.FansOn ℓ q Y (Faces.free K) (Labels.nb s.f) :=
    fun i hi => s.fits i (.inl (mem_filter.mp hi).2)
  have hh : Faces.FansOn ℓ q Y (Faces.free K) (Faces.select ℓ q Y) :=
    Faces.select_on fun i hi => ⟨_,hg i hi⟩
  have he : Faces.freeArea ℓ q K Y = Faces.normalized ℓ Y (Faces.free K) (Labels.nb s.f) := by
    unfold Faces.freeArea Faces.normalized Faces.occupied
    rw [Faces.sum_independent s.small hh hg (fun i j k => Faces.area (Y i) (Y j) (Y k))]
  have h₁ := (abs_le.mp (Faces.area_linear hl s.small hg)).2
  rw [Faces.free_card,Faces.fixed_card,← he] at h₁
  have h₂ := radial_le s
  have h₃ : Faces.radial aLJ (Gen.resc ℓ Y) (Faces.free K) (Labels.nb s.f) =
      Faces.radial ℓ Y (Faces.free K) (Labels.nb s.f) := by
    have := aLJ_pos
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [Labels.resc_norm hl]; field_simp
  rw [h₃] at h₂
  have h₄ : (Labels.kCount K:ℝ)+Labels.lCount K = Fintype.card I := by exact_mod_cast Labels.counts K
  unfold budget Faces.radial at h₂
  unfold budget
  linarith only [h₁,h₂,h₄,Labels.strain_nonneg q (Gen.resc ℓ Y),
    Nat.cast_nonneg (α := ℝ) (Labels.kCount K)]

theorem large_power (hp : 4 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] {K : I → Prop} {q ℓ : ℝ} {Y : I → Plane},
    0 < ℓ → q ≤ 1/10000 →
    let y := Gen.resc ℓ Y
    (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q 4 →
      sumPower p y / Gen.Z p - Fintype.card I +
        p/2*(Faces.freeArea ℓ q K Y-Fintype.card I) ≤ C*(Labels.kCount K+Labels.strain q y) := by
  obtain ⟨A,hA,h⟩ := power_sum hp
  have hp' : 0 < p := by linarith
  refine ⟨10000*(A+p/6),by positivity,?_⟩
  intro I inst K q ℓ Y hl hq y hs hc
  have hq' : q ≤ 1/50 := by linarith
  let s : Stars K q y := ⟨Faces.select ℓ q Y,fun i hi => by
    obtain ⟨j,hj,hd⟩ := hi
    have he := hc j hj i hd
    rw [Faces.select,dite_eq_left he]; exact he.choose_spec,hq'⟩
  have h₁ := h s hs hq (hc.mono hq' (by norm_num : (2:ℝ) ≤ 4))
  have h₂ := mul_le_mul_of_nonneg_left (area_dilation hl s) hp'.le
  unfold budget at h₁ h₂
  linarith only [h₁,h₂]

end LJ.Exp.Finite.Exact
