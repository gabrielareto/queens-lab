module

public import OddQueens.Rounding
public import OddQueens.Data

@[expose] public section

/-!
The actual nine rows of Numeric.base, not a variable basis. These checks
use Finset sums and the exact definitions consumed by Frame. The inverse,
one-sided quadratic coefficients, gradient sensitivity and radii are
rechecked here, independently of the list reductions in Numeric.

Here some i denotes the ith integer direction and none the fixed shift.
For a coordinate, some j denotes an entry h to j, and none the g entry.
S scales all ten rows. qc is 8*S^2 times the matrix coefficient after
removing the positive diagonal part. The cancellation in the linear
form is handled by centring each gradient component at G/10^18.
-/
open Finset OddQueens.Model
namespace FixedBox
open Numeric
def row (x : List Row) (i : Index) : Row := x[i.val]?.getD G
def comp (v : Row) (j : Index) : ℤ := [v.h,v.a,v.b,v.c,v.m,v.l,v.r,v.i,v.j][j.val]?.getD 0
def mat (i j : Index) : ℤ := comp (row base i) j
def imat (i j : Index) : ℤ := comp (row inv i) j
def vrow (i : Dir) : Row :=
  match i with
  | none => shift
  | some k => scale (row base k)
def ec (i : Dir) : ℤ := |dot G (vrow i)| + size (vrow i)
def qc (w : Bool) (i j : Dir) : ℤ :=
  let v := vrow i
  let t := vrow j
  four w (add v t) - four w v - four w t - (if i = j then 2*max 0 (four w v) else 0)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem delta : ∀ i j : Index, ∑ k, imat i k * mat k j = if i = j then 1 else 0 := by
  decide +kernel
theorem linNum : 10^12 * (∑ i, ec i) ≤ 700 * 10^18 * S := by
  decide +kernel
theorem quadNum : ∀ w : Bool, (∑ i, ∑ j, |qc w i j|) ≤ 66400 * 8 * S^2 := by
  decide +kernel
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem spans (v : Index → R) :
    ∃ c : Index → R, ∀ j, ∑ i, c i * (mat i j:R) = v j := by
  refine ⟨fun i => ∑ k, v k * (imat k i:R), ?_⟩
  intro j
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, ← Int.cast_mul, ← Int.cast_sum, delta]
  simp

def coeff (R : Type) [Field R] (w : Bool) (i j : Dir) : R :=
  (qc w i j : R) / (8 * (S:R)^2)

theorem coeff_le (w : Bool) : (∑ i, ∑ j, |coeff R w i j|) ≤ 66400 := by
  have pos : 0 < 8 * (S:R)^2 := by
    exact_mod_cast (show (0:ℤ) < 8 * S^2 by decide +kernel)
  have bound : (∑ i, ∑ j, |(qc w i j:R)|) ≤ 66400 * 8 * (S:R)^2 := by
    exact_mod_cast quadNum w
  apply le_of_mul_le_mul_right _ pos
  have step (i j : Dir) : |coeff R w i j| * (8 * (S:R)^2) = |(qc w i j:R)| := by
    conv_lhs => rhs; rw [← abs_of_pos pos]
    rw [← abs_mul,coeff,div_mul_cancel₀ _ (ne_of_gt pos)]
  rw [← mul_assoc 66400]
  simp only [sum_mul,step]
  exact bound

def Boxed (p : Dir → R) : Prop :=
  ∀ i, |p i| * (10^18 * (S:R)) ≤ (ec i:R)

theorem thin_le (p : Dir → R) (h : Boxed p) : 10^12 * (∑ i, |p i|) ≤ 700 := by
  have pos : 0 < 10^18 * (S:R) := by
    exact_mod_cast (show (0:ℤ) < 10^18*S by decide +kernel)
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc, sum_mul, ← mul_assoc 700]
  have z : 10^12 * (∑ i, (ec i:R)) ≤ 700 * 10^18 * (S:R) := by
    exact_mod_cast linNum
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i))
    (by exact_mod_cast (show (0:ℕ) ≤ 10^12 by decide))) z

def concrete (phase goal : Index → R) (p : Dir → R) (hp : Boxed p) : Frame R where
  B := mat
  phase := phase
  goal := goal
  shift := fun j => (comp shift j:R) / (S:R)
  p := p
  white := coeff R true
  black := coeff R false
  span := spans
  thin := thin_le p hp
  wcost := coeff_le true
  bcost := coeff_le false

theorem concrete_threshold {X T : R} {n : ℕ} (big : 5*10^28 ≤ n)
    (pos : 0 ≤ X) (sq : X*X = (n:R))
    (phase goal : Index → R) (p : Dir → R) (hp : Boxed p)
    (nearest : ∀ x : R, ∃ z : ℤ, |2*((z:R)-x)| ≤ 1)
    (build : Build n X T (concrete phase goal p hp)) :
    let h : R := 16600 + 31*X/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ X :=
  threshold big pos sq _ nearest build
def coordinate (v : Row) (j : Dir) : ℤ :=
  match j with
  | none => v.g
  | some k => comp v k

theorem etrans : ∀ i : Dir, ec i =
    |∑ j, coordinate G j * coordinate (vrow i) j| + ∑ j, |coordinate (vrow i) j| := by
  decide +kernel

/-- Each real coefficient of the gradient is enclosed to within 10^(-18).
The interval certificate is in OddQueens.Intervals. -/
def Enclosed (g : Dir → R) : Prop :=
  ∀ j, |10^18*g j - (coordinate G j:R)| ≤ 1

def directional (g : Dir → R) (i : Dir) : R :=
  (∑ j, g j * (coordinate (vrow i) j:R)) / (S:R)

theorem from_intervals (g : Dir → R) (hg : Enclosed g) :
    Boxed (directional g) := by
  intro i
  have pos : 0 < (S:R) := by exact_mod_cast (show (0:ℤ) < S by decide +kernel)
  have f : 0 < 10^18 * (S:R) := by
    exact_mod_cast (show (0:ℤ) < 10^18*S by decide +kernel)
  let a := fun j => (coordinate G j:R)
  let v := fun j => (coordinate (vrow i) j:R)
  have est : |∑ j, (10^18*g j - a j)*v j| ≤ ∑ j, |v j| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg j)
  have key : directional g i * (10^18 * (S:R)) =
      (∑ j, a j*v j) + ∑ j, (10^18*g j-a j)*v j := by
    unfold directional
    rw [mul_comm (10^18:R), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt pos)]
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    change (∑ j, g j*v j) * 10^18 = _
    ring
  conv_lhs => rhs; rw [← abs_of_pos f]
  rw [← abs_mul,key,etrans]
  simp only [Int.cast_add,Int.cast_abs,Int.cast_sum,Int.cast_mul]
  exact le_trans (abs_add_le _ _) (add_le_add le_rfl est)
theorem radius_data : ∀ j : Index, |comp shift j| + (∑ i, |mat i j|)*S ≤ 290*S := by
  decide +kernel

/-- All the solutions output by rounding satisfy the displacement bound
required to enter the cut windows. The tenth displacement is 1/2 by design. -/
theorem radius (z goal : Index → R) (u : Dir → R) (hu : ∀ j, |u j| ≤ 1)
    (repr : ∀ j, 2*(z j-goal j) = (comp shift j:R)/(S:R) +
                ∑ i, u (some i) * (mat i j:R)) (j : Index) :
    |z j-goal j| ≤ 145 := by
  have pos : 0 < (S:R) := by exact_mod_cast (show (0:ℤ) < S by decide +kernel)
  have total : |(comp shift j:R)| + (∑ i, |(mat i j:R)|)*(S:R) ≤ 290*(S:R) := by
    exact_mod_cast radius_data j
  have est : |∑ i, u (some i) * (mat i j:R)| ≤ ∑ i, |(mat i j:R)| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu (some i))
  have small : |(comp shift j:R)/(S:R)| + (∑ i, |(mat i j:R)|) ≤ 290 := by
    apply le_of_mul_le_mul_right _ pos
    rw [add_mul]
    have step : |(comp shift j:R)/(S:R)| * (S:R) = |(comp shift j:R)| := by
      conv_lhs => rhs; rw [← abs_of_pos pos]
      rw [← abs_mul,div_mul_cancel₀ _ (ne_of_gt pos)]
    rw [step]
    exact total
  have claim : |2*(z j-goal j)| ≤ 290 := by
    rw [repr]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl est).trans small)
  have two : (0:R) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)
  rw [abs_mul,abs_of_pos two] at claim
  linarith only [claim]
end FixedBox
