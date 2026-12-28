import LJExp.Labels.Returns
import Mathlib.Data.Fintype.Prod

/-! # Encoding a finite flat graph by first returns

The two permutations commute away from the fixed flags `D`. Every component
meets `D`. A row is marked if it meets `D` under horizontal iteration.
At each fixed flag record the address of its horizontal successor and the
address of its vertical successor. These five bounded fields determine
the graph up to a permutation fixing every flag of `D`.
-/

open Function
noncomputable section
namespace LJ.Exp.Labels

structure Flat {α : Type} (D : α → Prop) where
  H : Equiv.Perm α
  V : Equiv.Perm α
  comm : ∀ x, ¬D x → V (H x) = H (V x)
  reach : ∀ P : α → Prop, (∀ x, P x → ¬D x) →
    (∀ x, P x → P (H x)) → (∀ x, P x → P (V x)) → ∀ x, ¬P x

namespace Flat
variable {α : Type} [hα : Fintype α] {D : α → Prop}

def marked (g : Flat D) (x : α) := Hits g.H D x

def addr (g : Flat D) (x : α) : Clock α × α := (clock g.H D x, dest g.H D x)

def name (g : Flat D) (x : α) : Clock α × Clock α × α :=
  (clock g.V g.marked x, g.addr (dest g.V g.marked x))

abbrev Data {α : Type} [Fintype α] (D : α → Prop) :=
  Subtype D → (Clock α × α) × (Clock α × Clock α × α)

def data (g : Flat D) : Data D := fun d => (g.addr (g.H d), g.name (g.V d))

variable {g g' : Flat D} {x y : α}

omit [Fintype α] in
lemma marked_of (g : Flat D) (hx : D x) : g.marked x := ⟨0,hx⟩

lemma marked_H (g : Flat D) (x : α) : g.marked (g.H x) ↔ g.marked x := hits_iff _ _ _

lemma hits (g : Flat D) (x : α) : Hits g.V g.marked x := by
  by_contra he
  let P := fun x => ¬Hits g.V g.marked x
  have no (x) (h : P x) : ¬D x := fun d => h ⟨0,g.marked_of d⟩
  have ver (x) (h : P x) : P (g.V x) := fun hh => h ((hits_iff _ _ _).mp hh)
  have hor (x) (h : P x) : P (g.H x) := by
    rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero => exact h ⟨0, (g.marked_H x).mp hn⟩
    | succ n ih =>
      rw [iterate_succ_apply, g.comm x (no x h)] at hn
      exact ih _ (ver _ h) hn
  exact g.reach P no hor ver x he

lemma addr_inj (g : Flat D) : Injective g.addr := by
  intro x y h
  exact dest_inj (congrArg (fun p => p.1.val) h) (congrArg Prod.snd h)

lemma name_inj (g : Flat D) : Injective g.name := by
  intro x y h
  exact dest_inj (congrArg (fun p => p.1.val) h) (g.addr_inj (congrArg Prod.snd h))

lemma name_marked (h : g.name x = g'.name y) : g.marked x ↔ g'.marked y :=
  wait_transfer (g.hits x) (g'.hits y) (congrArg (fun p => p.1.val) h)

lemma name_on (hx : g.marked x) (hy : g'.marked y) :
    g.name x = g'.name y ↔ g.addr x = g'.addr y := by
  unfold name
  rw [dest_self hx, dest_self hy, Prod.mk.injEq]
  exact and_iff_right (Fin.ext (show wait _ _ _ = wait _ _ _ by rw [wait_zero hx, wait_zero hy]))

lemma fixed (g g' : Flat D) (hx : D x) : g.name x = g'.name x := by
  rw [name_on (g.marked_of hx) (g'.marked_of hx), addr, addr, dest_self hx, dest_self hx]
  exact Prod.ext (Fin.ext ((wait_zero hx g.H).trans (wait_zero hx g'.H).symm)) rfl

def RowMatch (g g' : Flat D) (x y : α) :=
  g.marked x ∧ g'.marked y ∧ g.addr x = g'.addr y

lemma row_step (h : g.data = g'.data) (hxy : RowMatch g g' x y) :
    RowMatch g g' (g.H x) (g'.H y) := by
  obtain ⟨hx,hy,he⟩ := hxy
  refine ⟨(g.marked_H _).mpr hx, (g'.marked_H _).mpr hy, ?_⟩
  have hw : wait g.H D x = wait g'.H D y := congrArg (fun p => p.1.val) he
  have hd : dest g.H D x = dest g'.H D y := congrArg Prod.snd he
  have hf := wait_transfer hx hy hw
  by_cases e : D x
  · rw [dest_self e, dest_self (hf.mp e)] at hd
    subst y
    exact congrArg Prod.fst (congrFun h ⟨x,e⟩)
  obtain ⟨hx1,hx2⟩ := advance hx e
  obtain ⟨hy1,hy2⟩ := advance hy (mt hf.mpr e)
  exact Prod.ext (Fin.ext (show wait g.H D (g.H x) = wait g'.H D (g'.H y) by omega))
    (hx2.symm.trans (hd.trans hy2))

lemma row_back (h : g.data = g'.data) (hxy : RowMatch g g' (g.H x) (g'.H y)) :
    RowMatch g g' x y :=
  back (P := fun p : α × α => RowMatch g g' p.1 p.2)
    (g.H.prodCongr g'.H) (fun _ => row_step h) (x := (x,y)) hxy

omit hα in
/-- Before a vertical walk reaches a marked row, translating the walk
one step horizontally neither changes its length nor disrupts commutation. -/
lemma slide (g : Flat D) [Fintype α] (x : α) :
    wait g.V g.marked (g.H x) = wait g.V g.marked x ∧
      dest g.V g.marked (g.H x) = g.H (dest g.V g.marked x) := by
  let rec aux (n : ℕ) (x : α) (hn : wait g.V g.marked x ≤ n) :
      wait g.V g.marked (g.H x) = wait g.V g.marked x ∧
        dest g.V g.marked (g.H x) = g.H (dest g.V g.marked x) := by
    by_cases hm : g.marked x
    · have hm' := (g.marked_H _).mpr hm
      rw [wait_zero hm, wait_zero hm', dest_self hm, dest_self hm']; exact ⟨rfl,rfl⟩
    obtain ⟨h1,h2⟩ := advance (g.hits x) hm
    obtain ⟨h3,h4⟩ := advance (g.hits (g.H x)) (mt (g.marked_H _).mp hm)
    rw [g.comm x (mt g.marked_of hm)] at h3 h4
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b⟩ := aux n (g.V x) (by omega)
      rw [h1,h2,h3,h4,a,b]; exact ⟨rfl,rfl⟩
  exact aux _ x le_rfl

lemma horiz (h : g.data = g'.data) (hxy : g.name x = g'.name y) :
    g.name (g.H x) = g'.name (g'.H y) := by
  obtain ⟨a,b⟩ := g.slide x
  obtain ⟨c,d⟩ := g'.slide y
  refine Prod.ext (Fin.ext ?_) ?_
  · exact a.trans ((congrArg (fun p => p.1.val) hxy).trans c.symm)
  · change g.addr (dest _ _ _) = g'.addr (dest _ _ _)
    rw [b,d]
    exact (row_step h ⟨at_dest (g.hits x), at_dest (g'.hits y), congrArg Prod.snd hxy⟩).2.2

lemma horiz_back (h : g.data = g'.data) (hxy : g.name (g.H x) = g'.name (g'.H y)) :
    g.name x = g'.name y :=
  back (P := fun p : α × α => g.name p.1 = g'.name p.2)
    (g.H.prodCongr g'.H) (fun _ => horiz h) (x := (x,y)) hxy

/-- On a marked row the vertical transition propagates backward until the
next fixed flag. This is why we only record it at the fixed flags. -/
lemma vert_on (h : g.data = g'.data) (hxy : RowMatch g g' x y) :
    g.name (g.V x) = g'.name (g'.V y) := by
  let rec aux (n : ℕ) (x y : α) (hxy : RowMatch g g' x y) (hn : wait g.H D x ≤ n) :
      g.name (g.V x) = g'.name (g'.V y) := by
    have hw : wait g.H D x = wait g'.H D y := congrArg (fun p => p.1.val) hxy.2.2
    have hf := wait_transfer hxy.1 hxy.2.1 hw
    by_cases hx : D x
    · have hd : dest g.H D x = dest g'.H D y := congrArg Prod.snd hxy.2.2
      rw [dest_self hx, dest_self (hf.mp hx)] at hd
      subst y; exact congrArg Prod.snd (congrFun h ⟨x,hx⟩)
    have h1 := (advance hxy.1 hx).1
    cases n with
    | zero => omega
    | succ n =>
      apply horiz_back h
      rw [← g.comm x hx, ← g'.comm y (mt hf.mpr hx)]
      exact aux n _ _ (row_step h hxy) (by omega)
  exact aux _ x y hxy le_rfl

lemma vert (h : g.data = g'.data) (hxy : g.name x = g'.name y) :
    g.name (g.V x) = g'.name (g'.V y) := by
  have h1 := name_marked hxy
  by_cases hx : g.marked x
  · exact vert_on h ⟨hx, h1.mp hx, (name_on hx (h1.mp hx)).mp hxy⟩
  obtain ⟨a,b⟩ := advance (g.hits x) hx
  obtain ⟨c,d⟩ := advance (g'.hits y) (mt h1.mpr hx)
  have hw : wait g.V g.marked x = wait g'.V g'.marked y := congrArg (fun p => p.1.val) hxy
  refine Prod.ext (Fin.ext ?_) ?_
  · change wait g.V g.marked (g.V x) = wait g'.V g'.marked (g'.V y)
    omega
  · change g.addr (dest _ _ _) = g'.addr (dest _ _ _)
    rw [← b,← d]; exact congrArg Prod.snd hxy

lemma all_match (h : g.data = g'.data) (x : α) : ∃ y, g.name x = g'.name y := by
  let P := fun x => ∃ y, g.name x = g'.name y
  have hH (x) : P x → P (g.H x) := fun ⟨_,he⟩ => ⟨_,horiz h he⟩
  have hV (x) : P x → P (g.V x) := fun ⟨_,he⟩ => ⟨_,vert h he⟩
  exact not_not.mp (g.reach (fun i => ¬ P i)
    (fun i hi hd => hi ⟨i,fixed g g' hd⟩) (fun _ => mt (back g.H hH))
    (fun _ => mt (back g.V hV)) x)

theorem decode (h : g.data = g'.data) :
    ∃ e : Equiv.Perm α, (∀ x, D x → e x = x) ∧
      (∀ x, e (g.H x) = g'.H (e x)) ∧ ∀ x, e (g.V x) = g'.V (e x) := by
  choose f hf using all_match h
  have hi : Injective f := fun i j h => g.name_inj ((hf i).trans (by rw [h, ← hf]))
  refine ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩, fun i hd => ?_,
    fun i => ?_, fun i => ?_⟩
  · exact g'.name_inj ((hf i).symm.trans (fixed g g' hd))
  · exact g'.name_inj ((hf _).symm.trans (horiz h (hf i)))
  · exact g'.name_inj ((hf _).symm.trans (vert h (hf i)))

end Flat
end LJ.Exp.Labels
