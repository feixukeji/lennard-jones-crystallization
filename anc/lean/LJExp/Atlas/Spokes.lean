import LJExp.Atlas.Compass
import LJExp.Faces.Linear

/-! # First and second moments of a step, summed over flags -/

open Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap
open Labels (Flag Stars)
open Six (Z Z_norm Z_sub)

variable {I : Type} {P K : I → Prop} {q : ℝ} {y : I → Plane} (s : Stars P q y)

lemma spoke_le (i : I) (k : Fin 6) : ‖spoke s i k‖ ≤ 2 := by
  rw [spoke,Z_norm aLJ_pos,div_le_iff₀ aLJ_pos]
  have h := hop s (i,0) k
  rw [dest_nb,zero_add] at h
  exact h.trans (by linarith [aLJ_pos])

lemma spoke_approx {r : ℝ} {i : I} (h : Local.HexAt r y i (Labels.nb s.f i))
    (hr : r ≤ 1/50) (k : Fin 6) :
    ‖conj (root k)*spoke s i k-spoke s i 0‖ ≤ 4*r := by
  have ha := aLJ_pos
  have h₀ := mul_nonneg h.tau_nonneg ha.le
  have h₁ := h.approx hr k
  have h₂ : (if (k:ℕ) ≤ 3 then ((k:ℕ):ℝ) else 6-((k:ℕ):ℝ)) ≤ 3 := by
    fin_cases k <;> norm_num
  have e (x : Plane) : root k * Z aLJ x = Z aLJ (Local.rp k x) := by
    rw [Z,Z,root_rp,root,mul_div_assoc]
  have eq : conj (root k)*spoke s i k-spoke s i 0 =
      conj (root k)*(spoke s i k-root k*spoke s i 0) := by
    rw [mul_sub,← mul_assoc,conj_unit (root_norm _),one_mul]
  rw [eq,norm_mul,RCLike.norm_conj,root_norm,one_mul,spoke,spoke,e,← Z_sub,
    Z_norm ha,div_le_iff₀ ha]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_right h₂ h₀]

lemma axis_close {r : ℝ} {i : I} (h : Local.HexAt r y i (Labels.nb s.f i))
    (hr : r ≤ 1/50) (k : Fin 6) :
    ‖spoke s i k-frame s (i,k)‖ ≤ 16*r := by
  let x := spoke s i 0
  have ha := aLJ_pos
  have hrad : |‖x‖-1| ≤ r := by
    apply Six.radial ha
    rw [div_sub_one (by positivity : aLJ^2 ≠ 0),abs_div,abs_of_pos (sq_pos_of_pos ha),
      div_le_iff₀ (sq_pos_of_pos ha)]
    exact h.len 0
  have h₁ : ‖x-direction x‖ ≤ r := by
    rw [show x-direction x = (↑(‖x‖-1 : ℝ) : ℂ)*direction x by
      rw [Complex.ofReal_sub,sub_mul,scale_dir,Complex.ofReal_one,one_mul],
      norm_mul,dir_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hrad
  have h₂ (j : Fin 6) : ‖conj (root j)*spoke s i j-direction x‖ ≤ 5*r := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    exact (add_le_add (spoke_approx s h hr j) h₁).trans_eq (by ring)
  have h₃ : ‖axis s i - 6*direction x‖ ≤ 30*r := by
    have e : 6*direction x = ∑ _ : Fin 6, direction x := by simp
    rw [axis,e,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => h₂ j)).trans ?_)
    simp; linarith
  have he : ‖spoke s i k-frame s (i,k)‖ = ‖conj (root k)*spoke s i k-direction (axis s i)‖ := by
    rw [← show ‖conj (root k)‖ * ‖spoke s i k-frame s (i,k)‖ = ‖spoke s i k-frame s (i,k)‖
      by rw [RCLike.norm_conj,root_norm,one_mul],← norm_mul,mul_sub,frame,mul_left_comm,
      conj_unit (root_norm _),mul_one]
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (direction x) _).trans ?_
  linarith only [h₂ k,h₃,dir_close (w := axis s i) (dir_norm x),h.tau_nonneg]

def edgeError (k : Fin 6) (z : Flag I) := vector s z (roll s k z) - root k

lemma edge_norm (k : Fin 6) (z : Flag I) :
    ‖edgeError s k z‖ = ‖spoke s z.1 (z.2+k)-frame s (Labels.turn k z)‖ := by
  rw [edgeError,edge,← mul_sub_one,norm_mul,root_norm,one_mul,unit_sub (frame_unit s _)]

lemma turn_edge (k : Fin 6) (z : Flag I) : ‖turnError s z (roll s k z)‖^2 ≤
    2*(‖edgeError s k z‖^2+‖edgeError s (k+3) (roll s k z)‖^2) := by
  let w := roll s k z
  have he (u v : Flag I) (j : Fin 6) (e : roll s j u = v) :
      ‖edgeError s j u‖ = ‖Z aLJ (y v.1-y u.1)-frame s u * root j‖ := by
    rw [edge_norm,frame_turn,← e,spoke]
    rfl
  have hb : (roll s (k+3) w).1 = z.1 := back s z k
  rw [turn_norm,he z w _ rfl,he w _ _ rfl,hb,root_add,root_three,mul_neg_one,
    ← neg_sub (y w.1) (y z.1)]
  have e : Z aLJ (-(y w.1-y z.1)) = -Z aLJ (y w.1-y z.1) := by
    rw [Z,Z,show toC (-(y w.1-y z.1)) = -toC (y w.1-y z.1) from rfl,neg_div]
  rw [e,mul_neg,neg_sub_neg,norm_sub_rev (frame s w * root k)]
  rw [← mul_one (‖frame s w-frame s z‖),← root_norm k,← norm_mul,sub_mul]
  let x := Z aLJ (y w.1-y z.1)
  have h := norm_sub_le_norm_sub_add_norm_sub (frame s w * root k) x (frame s z * root k)
  rw [norm_sub_rev _ x] at h
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖x-frame s z*root k‖-‖x-frame s w*root k‖)]

variable [Fintype I]

def budget (K : I → Prop) (q : ℝ) (y : I → Plane) :=
  10000 * (Labels.kCount K + Labels.strain q y)

lemma budget_nn (K : I → Prop) (q : ℝ) (y : I → Plane) : 0 ≤ budget K q y := by
  have := Labels.strain_nonneg q y
  unfold budget; positivity

lemma edges_sq (hp : ∀ i, ¬K i → ¬P i) (k : Fin 6) :
    ∑ z, ‖edgeError s k z‖^2 ≤ budget K q y / 4 := by
  let d := fun i => (if K i then (1:ℝ) else 0) + Labels.deviation q y i ^ 2
  have h (z : Flag I) : ‖edgeError s k z‖^2 ≤ 256*d z.1 := by
    rw [edge_norm]
    by_cases hx : K z.1
    · have hu := (norm_sub_le _ _).trans (add_le_add (spoke_le s z.1 (z.2+k))
        (frame_unit s (Labels.turn k z)).le)
      unfold d
      rw [ite_eq_left hx]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (Labels.deviation q y z.1)]
    obtain ⟨hle,hg⟩ := Labels.deviation_spec (s.fits z.1 (.inl (hp _ hx)))
    have hu := axis_close s hg (hle.trans s.small) (z.2+k)
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    unfold d; rw [ite_eq_right hx]; ring
  have hd : ∑ i, d i = Labels.kCount K + Labels.strain q y := by
    simp only [d,sum_add_distrib,sum_boole,Labels.kCount,Fintype.card_subtype,Labels.strain]
  refine (sum_le_sum (fun z _ => h z)).trans ?_
  rw [← mul_sum,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hd]
  unfold budget
  push_cast
  linarith only [Labels.strain_nonneg q y,Nat.cast_nonneg (α := ℝ) (Labels.kCount K)]

lemma turn_sq (hp : ∀ i, ¬K i → ¬P i) (k : Fin 6) :
    ∑ z, ‖turnError s z (roll s k z)‖^2 ≤ budget K q y := by
  refine (sum_le_sum (fun z _ => turn_edge s k z)).trans ?_
  rw [← mul_sum,sum_add_distrib,
    Equiv.sum_comp (roll s k) (fun z => ‖edgeError s (k+3) z‖^2)]
  linarith only [edges_sq s hp k,edges_sq s hp (k+3)]

end LJ.Exp.Atlas
