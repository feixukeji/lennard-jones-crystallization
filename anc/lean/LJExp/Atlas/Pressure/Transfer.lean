import LJExp.Atlas.Pressure.Cover

/-! # Telescoping translated tile sums over the flags -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t B : ℝ} {d M : ℕ} {z : Flag I} (s : Stars (Gap.far K y R) q y)
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)

def localSum (x : I → ℝ) (d : ℕ) (z : Flag I) :=
  ∑ a ∈ tile 0 d, x (Gap.move s a z).1

def total (x : I → ℝ) (d : ℕ) := ∑ z ∈ active K y d, localSum s x d z

lemma tile_one : tile 0 1 = {0} := by
  ext i
  simp only [tile,axis,mem_product,mem_Ico,mem_singleton,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  omega

lemma total_one (e : J ↪ I) (he : ∀ i, K i ↔ i ∉ Set.range e) (x : I → ℝ) :
    total s x 1 = 6 * ∑ j, x (e j) := by
  have ha : active K y 1 = (univ.image e) ×ˢ (univ : Finset (Fin 6)) := by
    ext z; simp [active_iff,he,Set.mem_range]
  rw [total,ha,sum_product,sum_image e.injective.injOn]
  simp only [localSum,tile_one,sum_singleton,Gap.move_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]

omit [Fintype I] in
include hs hq hR in
lemma split_local (hd : 1 ≤ d) (hz : deep K y z.1 (10000*((2*d:ℕ):ℝ))) (x : I → ℝ) :
    ∑ k, localSum s x d (translate s d k z) = localSum s x (2*d) z := by
  have h : deep K y z.1 (100*d+40) := hz.mono (by
    push_cast; linarith [show 1 ≤ (d:ℝ) by exact_mod_cast hd])
  unfold localSum
  rw [tile_split 0 d]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_tile (corner 0 d k)]
  refine sum_congr rfl fun a ha => ?_
  rw [translate,compose_at s hs hq hR h (corner_box d k) (tile_in d ha)]

include hs hq hR in
lemma transfer (hd : 1 ≤ d) (x : I → ℝ) (hb : 0 ≤ B)
    (hx : ∀ z ∈ active K y d, localSum s x d z ≤ B) :
    total s x d/(d:ℝ)^2 ≤ total s x (2*d)/((2*d:ℕ):ℝ)^2 + coverCost*(pins K).card*B := by
  let U := active K y d
  let V := active K y (2*d)
  let v := fun k z => localSum s x d (translate s d k z)
  let C := coverCost*(pins K).card*(d:ℝ)^2*B
  have step (k : Corners) : total s x d ≤ (∑ z ∈ V, v k z) + C := by
    let W := V.image (translate s d k)
    have hsub : W ⊆ U := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact shift_active s hd k hw
    have h' := near_count (K := K) hs hd (U \ W) fun _ hi => shift_near s k (mem_sdiff.mp hi).2
    have hh : ∑ z ∈ U \ W, localSum s x d z ≤ C := by
      refine (sum_le_sum fun i hi => hx i (mem_sdiff.mp hi).1).trans ?_
      rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right h' hb
    rw [sum_sdiff_eq_sub hsub,show W = _ from rfl,sum_image (translate s d k).injective.injOn] at hh
    exact sub_le_iff_le_add'.mp hh
  have h := sum_le_sum (s := univ) fun k _ => step k
  have e : (∑ k : Corners, ∑ z ∈ V, v k z) = total s x (2*d) := by
    rw [sum_comm]
    exact sum_congr rfl fun z hz => split_local s hs hq hR hd
      ((active_iff.mp hz).2.resolve_left (by omega)) x
  rw [sum_add_distrib,e,sum_const,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  push_cast at h ⊢
  unfold C at h
  field_simp
  linarith only [h]

include hs hq hR in
theorem transfer_all (hy : ∀ i j, ‖y i-y j‖ ≤ M*aLJ) (hk : ∃ i, K i)
    (x : I → ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hx : ∀ j, ∀ z ∈ active K y (2^j), localSum s x (2^j) z ≤ f j)
    {N : ℕ} (hn : 1 ≤ N) (hM : M ≤ 2^N) :
    total s x 1 ≤ coverCost*(pins K).card * ∑ j ∈ range N, f j := by
  let g := fun j : ℕ => total s x (2^j)/(((2:ℕ)^j:ℕ):ℝ)^2
  have h (j : ℕ) : g j - g (j+1) ≤ coverCost*(pins K).card * f j := by
    rw [sub_le_iff_le_add']
    unfold g
    rw [pow_succ' (2:ℕ) j]
    exact transfer s hs hq hR (by exact Nat.one_le_pow _ _ (by decide)) x (hf j) (hx j)
  have ha : active K y (2^N) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hn' : 1 < (2:ℕ)^N := one_lt_pow₀ (by decide) (by omega)
    have h' := deep_size hy hk ((active_iff.mp hz).2.resolve_left hn'.ne')
    omega
  have hh := sum_le_sum (s := range N) fun j _ => h j
  rw [sum_range_sub',← mul_sum] at hh
  simpa only [g,total,ha,sum_empty,zero_div,sub_zero,pow_zero,Nat.cast_one,one_pow,div_one] using hh

end LJ.Exp.Atlas.Pressure
