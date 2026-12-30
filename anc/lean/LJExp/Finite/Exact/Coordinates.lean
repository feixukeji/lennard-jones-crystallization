import LJExp.Finite.Exact.HardCore
import LJExp.Finite.PeriodicCut

/-! # A moving fundamental parallelogram for periodic cuts -/

open MeasureTheory Filter Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open LowStatement (TorusCell)
open Local (perShift)

variable {g h b₁ b₂ : Site} {m n a u s : ℝ} {N : ℕ}

def coords (a : ℝ) (g h : Site) (x : Plane) : Plane :=
  let G := triPoint a g
  let H := triPoint a h
  !₂[Local.cross x H / Local.cross G H, Local.cross G x / Local.cross G H]

lemma coords_cont (a : ℝ) (g h : Site) : Continuous (coords a g h) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Local.cross] <;> fun_prop

lemma coords_affine (a : ℝ) (g h : Site) (x y : Plane) (r t : ℝ) :
    coords a g h (r • x + t • y) = r • coords a g h x + t • coords a g h y := by
  ext i
  fin_cases i <;> simp [coords,Local.cross] <;> ring

lemma coords_sub (a : ℝ) (g h : Site) (x y : Plane) :
    coords a g h (x-y) = coords a g h x - coords a g h y := by
  simpa [sub_eq_add_neg] using coords_affine a g h x y 1 (-1)

lemma det_eq (a : ℝ) (g h : Site) :
    Local.cross (triPoint a g) (triPoint a h) = a^2*(√3/2)*(Low.dt g h:ℝ) := by
  simp [Local.cross,triPoint,Low.dt]; ring

lemma coords_period (ha : 0 < a) (hd : Low.dt g h ≠ 0) (x : Plane) (p : Site) :
    coords a g h (x + triPoint a (perShift g h p)) = coords a g h x + !₂[(p.1:ℝ),(p.2:ℝ)] := by
  let G := triPoint a g
  let H := triPoint a h
  have h₀ : Local.cross G H ≠ 0 := by
    rw [det_eq]
    have : (Low.dt g h : ℝ) ≠ 0 := by exact_mod_cast hd
    positivity
  rw [perShift,Low.tri_comb]
  change coords a g h (x + ((p.1:ℝ) • G + (p.2:ℝ) • H)) = _
  ext i
  fin_cases i
  · change Local.cross _ H / Local.cross G H = Local.cross x H / Local.cross G H + p.1
    field_simp
    simp only [Local.cross,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  · change Local.cross G _ / Local.cross G H = Local.cross G x / Local.cross G H + p.2
    field_simp
    simp only [Local.cross,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring

lemma reduce_periods (ha : 0 < Gen.spacing m n) (hd : Low.dt b₁ b₂ ≠ 0)
    (hu : 0 < u) (hw : u ≤ wPer m n b₁ b₂) :
    ∃ g h : Site, Low.dt g h ≠ 0 ∧ periods g h = periods b₁ b₂ ∧
      ∀ x y, ‖coords (Gen.spacing m n) g h x - coords (Gen.spacing m n) g h y‖ ≤ 4*‖x-y‖/u := by
  let Γ := periods b₁ b₂
  have hi : Γ.index ≠ 0 := by rw [periods_index hd]; omega
  obtain ⟨g,hg,h,hh,hg₀,hh₀,hd',hq,hs⟩ := Low.exists_reduced Γ hi
  refine ⟨g,h,hd',?_,?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨z,rfl⟩ := mem_periods.mp hp
      exact Γ.add_mem (Γ.zsmul_mem hg _) (Γ.zsmul_mem hh _)
    · intro hp
      obtain ⟨i,j,e⟩ := hs p hp
      exact mem_periods.mpr ⟨(i,j),e.symm⟩
  let a := Gen.spacing m n
  let G := triPoint a g
  let H := triPoint a h
  have hG : u ≤ ‖G‖ := hw.trans (period_length hg hg₀)
  have hH : u ≤ ‖H‖ := hw.trans (period_length hh hh₀)
  have h₁ : ‖G‖*‖H‖ ≤ a^2*|(Low.dt g h:ℝ)| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hq' : (Low.qf g:ℝ)*Low.qf h ≤ (Low.dt g h:ℝ)^2 := by exact_mod_cast hq
    unfold G H
    rw [mul_pow,Low.norm_sq_tri,Low.norm_sq_tri,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg (a^2))]
  have h₂ : ‖G‖*‖H‖ ≤ 2*|Local.cross G H| := by
    rw [det_eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2*(√3/2))]
    linarith only [h₁,mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 3))
      (show 0 ≤ a^2*|(Low.dt g h:ℝ)| by positivity)]
  have hd₀ : 0 < |Local.cross G H| := by
    linarith only [h₂,mul_pos (hu.trans_le hG) (hu.trans_le hH)]
  intro x y
  rw [← coords_sub,show 4*‖x-y‖/u = 2*(2*‖x-y‖/u) by ring]
  refine Local.norm_le_of_coord fun i => ?_
  fin_cases i
  · change |Local.cross (x-y) H / Local.cross G H| ≤ _
    rw [abs_div,div_le_div_iff₀ hd₀ hu]
    linarith only [mul_le_mul_of_nonneg_right (Local.cross_abs_le (x-y) H) hu.le,
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hG (norm_nonneg H)).trans h₂)
        (norm_nonneg (x-y))]
  · change |Local.cross G (x-y) / Local.cross G H| ≤ _
    rw [abs_div,div_le_div_iff₀ hd₀ hu]
    linarith only [mul_le_mul_of_nonneg_right (Local.cross_abs_le G (x-y)) hu.le,
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hH (norm_nonneg G)).trans h₂)
        (norm_nonneg (x-y))]

def winding (a : ℝ) (g h : Site) (s : ℝ) (x : Plane) := grid 1 s (coords a g h x)

lemma wind_add (ha : 0 < a) (hd : Low.dt g h ≠ 0) (s : ℝ) (x : Plane) (p : Site) :
    winding a g h s (x+triPoint a (perShift g h p)) = winding a g h s x + p := by
  unfold winding grid
  rw [coords_period ha hd]
  ext <;> simp [add_right_comm _ _ s,Int.floor_add_intCast]

def wrap (a : ℝ) (g h : Site) (s : ℝ) (x : Plane) :=
  x - triPoint a (perShift g h (winding a g h s x))

lemma wrap_add (ha : 0 < a) (hd : Low.dt g h ≠ 0) (s : ℝ) (x : Plane) (p : Site)
    (hp : p ∈ periods g h) : wrap a g h s (x+triPoint a p) = wrap a g h s x := by
  obtain ⟨q,rfl⟩ := mem_periods.mp hp
  rw [wrap,wind_add ha hd,Local.perShift_add,Low.triPoint_add',add_sub_add_right_eq_sub]
  rfl

def cell (a : ℝ) (g h : Site) (s : ℝ) := {x | winding a g h s x = 0}

lemma cell_eq (a : ℝ) (g h : Site) (s : ℝ) :
    cell a g h s = coords a g h ⁻¹' Local.square (origin 1 s 0) 1 :=
  Set.ext fun x => grid_iff one_pos (coords a g h x)

lemma convex_cell (a : ℝ) (g h : Site) (s : ℝ) : Convex ℝ (cell a g h s) := by
  rw [cell_eq]
  intro x hx y hy r t hr ht hrt
  rw [mem_preimage,coords_affine]
  exact convex_square _ _ hx hy hr ht hrt

lemma cell_fund (ha : 0 < a) (hd : Low.dt g h ≠ 0) (s : ℝ) :
    TorusCell a (periods g h) (cell a g h s) := by
  refine ⟨by rw [cell_eq]; exact (coords_cont _ _ _).measurable (Local.measurableSet_square _ _),?_⟩
  intro x
  refine ⟨perShift g h (-winding a g h s x),⟨mem_periods.mpr ⟨_,rfl⟩,?_⟩,?_⟩
  · exact (wind_add ha hd _ _ _).trans (add_neg_cancel _)
  · rintro p ⟨hp,hp'⟩
    obtain ⟨q,rfl⟩ := mem_periods.mp hp
    change winding _ _ _ _ _ = 0 at hp'
    rw [wind_add ha hd] at hp'
    rw [eq_neg_of_add_eq_zero_right hp']

end LJ.Exp.Finite.Exact
