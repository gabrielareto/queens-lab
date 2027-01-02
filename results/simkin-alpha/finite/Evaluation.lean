import IntLemma

/-! Evaluation of integer power coefficients by Horner's rule.
The derivative proof matches the integer routine on all lists, including
the empty list. No degree or coefficient-size hypothesis is required. -/
namespace PieceCert

private lemma ev_nil {K : Type} [Ring K] (x : K) : ev [] x = 0 := rfl
private lemma ev_cons {K : Type} [Ring K] (a : ℤ) (p : List ℤ) (x : K) :
    ev (a :: p) x = (a:K) + x * ev p x := rfl

private theorem ev_grad (k : ℕ) (p : List ℤ) (x : ℝ) :
    ev (grad k p) x = (k:ℝ) * ev p x + x * ev (diffZ p) x := by
  induction p generalizing k with
  | nil => simp [ev_nil,diffZ,grad]
  | cons a p ih =>
    rw [grad, ev_cons, ev_cons, show diffZ (a::p) = grad 1 p from rfl, ih (k+1), ih 1]
    push_cast
    ring

theorem derive (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ev p y) (ev (diffZ p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).fun_mul ih).const_add (a:ℝ)
    apply h.congr_deriv
    rw [show diffZ (a::p) = grad 1 p from rfl, ev_grad, Nat.cast_one]

theorem ev_bound (p : List ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    |ev p x| ≤ (sizeZ p:ℝ) := by
  induction p with
  | nil => simp [ev_nil,sizeZ]
  | cons a p ih =>
    rw [ev_cons,show sizeZ (a::p) = a.natAbs + sizeZ p from rfl, Nat.cast_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h := mul_le_mul hx ih (abs_nonneg _) (by norm_num)
    rw [one_mul] at h
    exact add_le_add le_rfl h

theorem ev_zero (p : List ℤ) : ev p (0:ℝ) = (p.headD 0:ℝ) := by
  cases p <;> simp [ev_nil,ev_cons]

theorem ev_cast (p : List ℤ) (x : ℚ) : ev p (x:ℝ) = ((ev p x : ℚ):ℝ) := by
  induction p with
  | nil => simp [ev_nil]
  | cons a p ih =>
    rw [ev_cons,ev_cons,ih,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]

#check derive
#check ev_bound
#check ev_zero
#check ev_cast
#print axioms derive
#print axioms ev_bound
#print axioms ev_zero
#print axioms ev_cast

end PieceCert
