import LJExp.Faces.Linear

/-!
# The area `J` of mutually neighbouring good triples

We identify the sum over complete corners divided by three with the
Lebesgue measure of a union defined solely by distances and the set of
good sites. In particular there is no choice of a global triangulation.
-/

open Set MeasureTheory
open scoped Classical ENNReal Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag)
open OAI.SharpPlanar (hexNat)
open Local (eu)

variable {ι : Type} {x : ι → Plane} {ν : Fan ι} {G : Finset ι} {ℓ q : ℝ}
  {p : Plane} {i j k : ι}

def complete (G : Finset ι) (ν : Fan ι) :=
  (flags G).filter fun z => ν z.1 z.2 ∈ G ∧ ν z.1 (z.2+1) ∈ G

/-- Open faces of mutually neighbouring sites in `G`. -/
def covered (ℓ : ℝ) (x : ι → Plane) (G : Finset ι) : Set Plane :=
  {p | ∃ i ∈ G, ∃ j ∈ G, ∃ k ∈ G, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧
    ‖x j-x i‖ ≤ 13/10*ℓ ∧ ‖x k-x i‖ ≤ 13/10*ℓ ∧ ‖x k-x j‖ ≤ 13/10*ℓ ∧
    p ∈ inside (x i) (x j) (x k)}

lemma inside_cycle {a b c : Plane} (hp : p ∈ inside a b c) : p ∈ inside b c a := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hp
  refine ⟨t,1-s-t,ht,by linarith,by linarith,?_⟩
  module

lemma inside_swap {a b c : Plane} (hp : p ∈ inside a b c) : p ∈ inside a c b := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hp
  exact ⟨t,s,ht,hs,by linarith,by rw [add_comm (t • _)]⟩

lemma complete_mem {z : Flag ι} :
    z ∈ complete G ν ↔ z.1 ∈ G ∧ ν z.1 z.2 ∈ G ∧ ν z.1 (z.2+1) ∈ G := by
  simp [complete,flags]

lemma complete_inside (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    {z : Flag ι} (hz : z ∈ complete G ν) : face x ν z ⊆ covered ℓ x G := by
  obtain ⟨hi,hj,hk⟩ := complete_mem.mp hz
  have hg := h _ hi
  have ha' := aLJ_pos
  have hn (b) := (Labels.radius_iff ha).mp
    ((hg.norm_le hq b).trans (by linarith : 101/100*aLJ ≤ 13/10*aLJ))
  intro p hp
  refine ⟨_,hi,_,hj,_,hk,hg.ne _,hg.ne _,(Labels.relax hg hq).injective'.ne
    ((by decide : ∀ a : Fin 6, a+1 ≠ a) _),hn _,hn _,(Labels.radius_iff ha).mp ?_,hp⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [(abs_le.mp ((Labels.relax hg hq).side z.2)).2,sq_nonneg aLJ]

lemma corner_of_mutual (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    (hi : i ∈ G) (hj : j ∈ G) (hk : k ∈ G) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (dji : ‖x j-x i‖ ≤ 13/10*ℓ) (dki : ‖x k-x i‖ ≤ 13/10*ℓ)
    (dkj : ‖x k-x j‖ ≤ 13/10*ℓ) (hp : p ∈ inside (x i) (x j) (x k)) :
    ∃ b : Fin 6, (i,b) ∈ complete G ν ∧ p ∈ face x ν (i,b) := by
  have hg := h i hi
  obtain ⟨b,hb⟩ := hg.cover j hji ((Labels.radius_iff ha).mpr dji)
  obtain ⟨d,hd⟩ := hg.cover k hki ((Labels.radius_iff ha).mpr dki)
  have hne : d ≠ b := fun e => hkj (hd.symm.trans ((congrArg (ν i) e).trans hb))
  have hlt : hexNat (eu d - eu b) < 3 := by
    by_contra! hge
    have hf := chord_far hg hq d b hge
    rw [hd,hb] at hf
    exact hf.not_ge ((Labels.radius_iff ha).mpr dkj)
  have he : ∀ d b : Fin 6, d ≠ b → hexNat (eu d - eu b) < 3 → d = b+1 ∨ b = d+1 := by decide
  rcases he d b hne hlt with rfl | rfl
  · refine ⟨b,complete_mem.mpr ⟨hi,?_,?_⟩,?_⟩ <;> simp only [face,hb,hd] <;> assumption
  · refine ⟨d,complete_mem.mpr ⟨hi,?_,?_⟩,?_⟩ <;> simp only [face,hb,hd]
    · exact hk
    · exact hj
    · exact inside_swap hp

lemma mutual_cover (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    (hp : p ∈ covered ℓ x G) :
    3 ≤ ((complete G ν).filter fun z => p ∈ face x ν z).card := by
  obtain ⟨i,hi,j,hj,k,hk,hji,hki,hkj,dji,dki,dkj,hp⟩ := hp
  have rev {a b : ι} (hd : ‖x a-x b‖ ≤ 13/10*ℓ) : ‖x b-x a‖ ≤ 13/10*ℓ :=
    (norm_sub_rev _ _).le.trans hd
  obtain ⟨b,hb,hb'⟩ := corner_of_mutual ha hq h hi hj hk hji hki hkj dji dki dkj hp
  obtain ⟨d,hd,hd'⟩ := corner_of_mutual ha hq h hj hk hi hkj hji.symm hki.symm
    dkj (rev dji) (rev dki) (inside_cycle hp)
  obtain ⟨e,he,he'⟩ := corner_of_mutual ha hq h hk hi hj hki.symm hkj.symm hji
    (rev dki) (rev dkj) dji (inside_cycle (inside_cycle hp))
  let T : Finset (Flag ι) := {(k,e),(j,d),(i,b)}
  have ht : T.card = 3 := by simp [T,hkj,hki,hji]
  rw [← ht]
  refine Finset.card_le_card ?_
  intro z hz
  simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact Finset.mem_filter.mpr ⟨he,he'⟩
  · exact Finset.mem_filter.mpr ⟨hd,hd'⟩
  · exact Finset.mem_filter.mpr ⟨hb,hb'⟩

lemma mutual_open (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    IsOpen (covered ℓ x G) := by
  have hu : covered ℓ x G = ⋃ z ∈ complete G ν, face x ν z := by
    refine le_antisymm ?_ (iUnion₂_subset fun z hz => complete_inside ha hq h hz)
    intro p hp
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (mutual_cover ha hq h hp))
    obtain ⟨hz',hp'⟩ := Finset.mem_filter.mp hz
    exact mem_iUnion₂.mpr ⟨z,hz',hp'⟩
  rw [hu]
  refine isOpen_iUnion fun z => isOpen_iUnion fun hz => ?_
  exact inside_open ((Labels.cross_iff ha _ _ _ _).mp ((h _ (complete_mem.mp hz).1).ccw z.2))

theorem mutual_volume (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    ENNReal.ofReal (∑ z ∈ complete G ν, weight x ν z) = 3 * volume (covered ℓ x G) := by
  have hm := (mutual_open ha hq h).measurableSet
  rw [sum_area ha h _ (fun _ hz => (complete_mem.mp hz).1), ← setLIntegral_const,
    ← lintegral_indicator hm]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ covered ℓ x G
  · rw [indicator_of_mem hp]
    have h1 : ((complete G ν).filter fun z => p ∈ face x ν z).card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (multiplicity ha hq h p)
    rw [h1.antisymm (mutual_cover ha hq h hp)]
    norm_num
  · rw [indicator_of_notMem hp]
    have he : ((complete G ν).filter fun z => p ∈ face x ν z) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz,hp'⟩ := Finset.mem_filter.mp hz
      exact hp (complete_inside ha hq h hz hp')
    simp [he]

/-- `J` is the area of the union divided by the cell area. -/
def J (ℓ : ℝ) (x : ι → Plane) (G : Finset ι) :=
  (volume (covered ℓ x G)).toReal / (√3/2 * ℓ^2)

lemma J_eq (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    J ℓ x G = (∑ z ∈ complete G ν, weight x ν z) / 3 / (√3/2 * ℓ^2) := by
  have h1 := congrArg ENNReal.toReal (mutual_volume ha hq h)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => by unfold weight area; positivity)),
    ENNReal.toReal_mul] at h1
  rw [J,h1]
  norm_num

lemma normalized_eq (ℓ : ℝ) (x : ι → Plane) (G : Finset ι) (ν : Fan ι) :
    normalized ℓ x G ν = (∑ z ∈ flags G, weight x ν z) / 3 / (√3/2 * ℓ^2) := by
  rw [flags,Finset.sum_product]; rfl

theorem J_le (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    J ℓ x G ≤ normalized ℓ x G ν := by
  rw [J_eq ha hq h,normalized_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => by unfold weight area; positivity

end LJ.Exp.Faces
