import ReflectCert
import Anchor
import IntegralCert
import Evaluation

namespace PieceCert
open AlphaBoard AlphaBoard.Pieces
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1400000

def evalQ (a : List ℤ) (rev : Bool) (x : ℚ) : ℚ :=
  AlphaBoard.horner a (if rev then 1-x else x) / (D:ℚ)

theorem sound {a : List ℤ} {v d : ℤ} {rev : Bool} (h : Evidence a v d rev) :
    LogModel (evalQ a rev) (d:ℚ) ((v:ℚ)/(PieceCert.unit:ℚ)) := by
  obtain ⟨p,c,r,k,src,up,lo,intg,der,anc⟩ := h
  let g := makeG p c d
  obtain ⟨cm,ci,cp⟩ := integral_cert intg
  refine ⟨coeff c,fun x => ev p x / (D:ℝ), fun x => ev g x / (S:ℝ),
    fun x => ev (diffZ p) x / (D:ℝ), fun x => ev (diffZ g) x / (S:ℝ),
    cm,ci,?_,?_,?_,?_,?_,?_⟩
  · intro x _
    have hp : evalQ a rev x = ev p x/(D:ℚ) := by rw [evalQ,input src]
    dsimp only
    constructor
    · rw [ev_cast,hp,Rat.cast_div,Rat.cast_intCast]
    · rw [ev_cast,hp,cp,← g_value p c d x,Rat.cast_div,Rat.cast_intCast]
  · intro x _
    exact (derive p x).div_const _
  · intro x _
    exact (derive g x).div_const _
  · intro x hx
    have q : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    exact make_bounds p up lo x hx (fun a => ev_bound a x q)
  · intro x hx
    have q : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    exact residual_bound der.2.2 (residual_packed der.1 der.2.1 x) (ev_bound r x q)
  · dsimp only
    rw [ev_zero,ev_zero]
    exact anchor anc

theorem all_models {b : ℕ} {a : List (List ℤ)} {s : List ℤ} {d : ℤ}
    (h : Checked d a s) (ha : a.length = b) (j : Fin (2*b)) :
    LogModel (physical a j) (d:ℚ) (paired b s j) := by
  have E := sound (at_row h (which j) (by rw [ha]; exact which_lt j)
    (decide (j.val < b)))
  have hp : evalQ (a[which j]?.getD []) (decide (j.val < b)) = physical a j := by
    funext x
    simp only [evalQ,physical,pieceVal,decide_eq_true_eq,D_cast]
  rw [hp,unit_cast] at E
  exact E

end PieceCert
#print axioms PieceCert.sound
#print axioms PieceCert.all_models
