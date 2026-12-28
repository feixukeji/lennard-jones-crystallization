import LJExp.Faces.FirstOrder

/-!
# Reindexing the rim edges of a collection of stars

If the first rim endpoint is also selected, the directed rim is a spoke
there. Its successor points to the old centre. This gives an injection of
the internal flags into the set of spokes, even when the second endpoint
is bad. We bound the unmatched part by packing around unselected sites.
-/

open Function Set
open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Local (rot6)
open Labels (Fan Flag)

variable {ι : Type} {x : ι → Plane} {ν : Fan ι} {F : Finset ι} {ℓ q : ℝ} {i : ι}

/-- Compatibility across a single edge requires just its two good endpoints. -/
theorem next_corner (hq : q ≤ 1/50)
    (h : Local.HexAt q x i (ν i)) (b : Fin 6)
    (hj : Local.HexAt q x (ν i b) (ν (ν i b))) :
    ∃ d : Fin 6, ν (ν i b) d = ν i (b+1) ∧ ν (ν i b) (d+1) = i := by
  have ha := aLJ_pos
  have hd : ‖x (ν i (b+1)) - x (ν i b)‖ ≤ 13/10*aLJ := by
    have h1 := (abs_le.mp ((Labels.relax h hq).side b)).2
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [sq_nonneg aLJ]
  have hin := (Labels.relax h hq).injective'
  obtain ⟨d,he⟩ := hj.cover _ (hin.ne (by exact (by decide : ∀ a : Fin 6, a+1 ≠ a) b)) hd
  refine ⟨d,he,Labels.unique_near h hq ?_⟩
  have h1 := (Labels.relax h hq).step le_rfl b
  have h2 := (Labels.relax hj hq).step le_rfl d
  rw [he] at h2
  have e : x (ν (ν i b) (d+1)) - x i =
      (x (ν (ν i b) (d+1)) - x (ν i b) - rot6 (x (ν i (b+1)) - x (ν i b))) +
      rot6 (x (ν i (b+1)) - x i - rot6 (x (ν i b) - x i)) := by
    rw [map_sub rot6 _ (rot6 _), Local.rot6_rot6]
    simp only [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [rot6.norm_map]
  linarith

def flags (F : Finset ι) := F ×ˢ (Finset.univ : Finset (Fin 6))

def tip (ν : Fan ι) (z : Flag ι) := ν z.1 z.2

def external (F : Finset ι) (ν : Fan ι) := (flags F).filter fun z => tip ν z ∉ F

private lemma sum_abs_bound {α : Type} (S : Finset α) (g : α → ℝ) (hg : ∀ z ∈ S, |g z| ≤ q) :
    |∑ z ∈ S, g z| ≤ S.card * q := by
  refine (Finset.abs_sum_le_sum_abs g _).trans ((Finset.sum_le_sum hg).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

lemma rim_to_spokes (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) :
    |(∑ z ∈ flags F, rim ℓ x ν z) - ∑ z ∈ flags F, spoke ℓ x ν z| ≤
      2 * (external F ν).card * q := by
  let T := (flags F).filter fun z => tip ν z ∈ F
  have hc (z : Flag ι) (hz : z ∈ flags F) := h z.1 (Finset.mem_product.mp hz).1
  have aux (z : Flag ι) : ∃ d : Fin 6, z ∈ T →
      ν (tip ν z) d = ν z.1 (z.2+1) ∧ ν (tip ν z) (d+1) = z.1 := by
    by_cases hz : z ∈ T
    · obtain ⟨hz',ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨d,hd⟩ := next_corner hq (hc _ hz') z.2 (h _ ht)
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun hh => (hz hh).elim⟩
  choose d hd using aux
  let f := fun z : Flag ι => (tip ν z, d z)
  let B := T.image f
  have hin : InjOn f (T : Set (Flag ι)) := by
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj he
    have e1 : ν i b = ν j c := congrArg Prod.fst he
    have e2 : d (i,b) = d (j,c) := congrArg Prod.snd he
    have e3 : i = j := by
      have h1 := (hd _ hi).2
      have h2 := (hd _ hj).2
      simp only [tip] at h1 h2
      rw [e1,e2,h2] at h1
      exact h1.symm
    subst j
    exact Prod.ext rfl ((Labels.relax (hc _ (Finset.mem_filter.mp hi).1) hq).injective' e1)
  have hsub : B ⊆ flags F := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_univ _⟩
  have he : ∑ z ∈ B, spoke ℓ x ν z = ∑ z ∈ T, rim ℓ x ν z := by
    rw [Finset.sum_image hin]
    refine Finset.sum_congr rfl fun z hz => ?_
    change stretch ℓ (x (ν (tip ν z) (d z)) - x (tip ν z)) = _
    rw [(hd z hz).1]; rfl
  have hcard : (flags F \ B).card = (external F ν).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_image_of_injOn hin] at h1
    have h2 : T.card + (external F ν).card = (flags F).card :=
      Finset.card_filter_add_card_filter_not (fun z => tip ν z ∈ F)
    omega
  have hr : (∑ z ∈ T, rim ℓ x ν z) + ∑ z ∈ external F ν, rim ℓ x ν z =
      ∑ z ∈ flags F, rim ℓ x ν z :=
    Finset.sum_filter_add_sum_filter_not _ (fun z => tip ν z ∈ F) _
  have h1 := sum_abs_bound (external F ν) (rim ℓ x ν) (q := q) (fun z hz =>
    (stretch_bounds ha (hc z (Finset.mem_filter.mp hz).1) z.2).2)
  have h2 := sum_abs_bound (flags F \ B) (spoke ℓ x ν) (q := q) (fun z hz =>
    (stretch_bounds ha (hc z (Finset.mem_sdiff.mp hz).1) z.2).1)
  have e : (∑ z ∈ flags F, rim ℓ x ν z) - ∑ z ∈ flags F, spoke ℓ x ν z =
      (∑ z ∈ external F ν, rim ℓ x ν z) - ∑ z ∈ flags F \ B, spoke ℓ x ν z := by
    rw [Finset.sum_sdiff_eq_sub hsub, he, ← hr]; ring
  rw [e]
  rw [hcard] at h2
  exact (abs_sub _ _).trans (by linarith)

lemma flags_at_tip (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) (j : ι) :
    (↑((external F ν).filter fun z => tip ν z = j).card : ℝ) ≤ 10 := by
  let T := (external F ν).filter fun z => tip ν z = j
  let y := Gen.resc ℓ x
  have hc (z : Flag ι) (hz : z ∈ T) : Local.HexAt q y z.1 (ν z.1) :=
    h _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
  have ht (z : Flag ι) (hz : z ∈ T) : tip ν z = j := (Finset.mem_filter.mp hz).2
  have hin : InjOn Prod.fst (T : Set (Flag ι)) := by
    rintro ⟨i,b⟩ hi ⟨i',c⟩ hi' (e : i = i')
    subst i'
    exact Prod.ext rfl ((Labels.relax (hc _ hi) hq).injective' ((ht _ hi).trans (ht _ hi').symm))
  have ha := aLJ_pos
  have hs : Local.Sep (98/100*aLJ) (fun z : Flag ι => y z.1) T :=
    fun u hu v hv huv => Labels.sep (hc v hv) hq (fun he => huv (hin hu hv he))
  have hb := Local.card_le_disc (by positivity) (show 0 ≤ 101/100*aLJ by positivity)
    T _ hs (y j) (fun u hu => by
      rw [norm_sub_rev, ← ht u hu]
      exact (hc u hu).norm_le hq _)
  refine hb.trans ?_
  rw [show 2 * (101/100*aLJ) / (98/100*aLJ) = 101/49 by field_simp; norm_num]
  norm_num

variable [Fintype ι]

theorem external_le (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) :
    ((external F ν).card : ℝ) ≤ 10 * Fᶜ.card := by
  have hm : ∀ z ∈ external F ν, tip ν z ∈ Fᶜ :=
    fun _ hz => Finset.mem_compl.mpr (Finset.mem_filter.mp hz).2
  have h1 := Finset.sum_le_sum (s := Fᶜ) fun j _ => flags_at_tip hq h j
  have h2 := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h1 h2
  rw [h2,mul_comm] at h1
  exact h1

end LJ.Exp.Faces
