module

public import OddQueens.Counting
public import OddQueens.Polynomial

@[expose] public section

/-!
Signed integer Horner enclosure. At each step we multiply the scale
by the same positive denominator. Rounding is never used.
-/
open FixedBox ExactRay.Jet
namespace Tube

def a : ℤ := 668664678341511715832801637426826
def d : ℤ := 100000000000000000000000000000000

structure Interval where
  den : ℤ
  l : ℤ
  h : ℤ

def run : List ℤ → Interval
  | [] => ⟨1,0,0⟩
  | c::cs =>
    let b := run cs
    ⟨d*b.den, d*b.den*c + (if 0 ≤ b.l then a else a+1)*b.l,
               d*b.den*c + (if 0 ≤ b.h then a+1 else a)*b.h⟩

def good (p : ExactRay.Jet) := 0 < (run p.val).l
instance (p : ExactRay.Jet) : Decidable (good p) := by unfold good; infer_instance

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {t : R}
structure Inside (t : R) : Prop where
  lo : (a:R) ≤ (d:R)*t
  hi : (d:R)*t ≤ (a:R)+1

theorem dp : 0 < (d:R) := by exact_mod_cast (show 0 < d by decide +kernel)

theorem Inside.large (h : Inside t) : 20 ≤ 3*t := by
  have b : 20*(d:R) ≤ 3*(a:R) := by exact_mod_cast (show 20*d ≤ 3*a by decide +kernel)
  apply (mul_le_mul_iff_right₀ (dp (R:=R))).mp
  linarith only [b,h.lo]

theorem enclose (h : Inside t) (cs : List ℤ) :
    0 < ((run cs).den:R) ∧ ((run cs).l:R) ≤ ((run cs).den:R)*eval t cs ∧
       ((run cs).den:R)*eval t cs ≤ ((run cs).h:R) := by
  induction cs with
  | nil => simp only [run,eval,Int.cast_one,Int.cast_zero,mul_zero,le_refl,and_true,zero_lt_one]
  | cons c cs ih =>
    let b := run cs
    have dt : 0 ≤ (d:R)*t := le_trans (by exact_mod_cast (show 0 ≤ a by decide +kernel)) h.lo
    have l : ((if 0 ≤ b.l then a else a+1:ℤ):R)*(b.l:R) ≤
        (d:R)*t*((b.den:R)*eval t cs) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2.1 dt)
      split
      next g => exact mul_le_mul_of_nonneg_right h.lo (by exact_mod_cast g)
      next g =>
        rw [Int.cast_add,Int.cast_one]
        exact mul_le_mul_of_nonpos_right h.hi (by exact_mod_cast (le_of_not_ge g))
    have u : (d:R)*t*((b.den:R)*eval t cs) ≤
        ((if 0 ≤ b.h then a+1 else a:ℤ):R)*(b.h:R) := by
      refine le_trans (mul_le_mul_of_nonneg_left ih.2.2 dt) ?_
      split
      next g =>
        rw [Int.cast_add,Int.cast_one]
        exact mul_le_mul_of_nonneg_right h.hi (by exact_mod_cast g)
      next g => exact mul_le_mul_of_nonpos_right h.lo (by exact_mod_cast (le_of_not_ge g))
    change 0 < ((d*b.den:ℤ):R) ∧
      ((d*b.den*c + (if 0 ≤ b.l then a else a+1)*b.l:ℤ):R) ≤ ((d*b.den:ℤ):R)*eval t (c::cs) ∧
      ((d*b.den:ℤ):R)*eval t (c::cs) ≤ ((d*b.den*c + (if 0 ≤ b.h then a+1 else a)*b.h:ℤ):R)
    simp only [eval,Int.cast_add,Int.cast_mul]
    exact ⟨mul_pos dp ih.1,by linarith only [l],by linarith only [u]⟩

theorem pos (h : Inside t) (p : ExactRay.Jet) (hp : good p) : 0 < ev t p := by
  have H := enclose h p.val
  have l : 0 < ((run p.val).l:R) := by exact_mod_cast (show 0 < (run p.val).l from hp)
  apply (mul_lt_mul_iff_right₀ H.1).mp
  rw [mul_zero]
  exact lt_of_lt_of_le l H.2.1

def factor (m : ℤ) : ExactRay.Jet := ⟨[m]⟩
omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma factor_ev (t : R) (m : ℤ) : ev t (factor m) = (m:R) := by
  change (m:R) + t*0 = (m:R)
  rw [mul_zero,add_zero]

open ExactRay
def fits (v : Jet) (s m : ℤ) : Prop :=
  good (factor s*v-factor (m-1)*D) ∧ good (factor (m+1)*D-factor s*v)
instance (v : Jet) (s m : ℤ) : Decidable (fits v s m) := by unfold fits; infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem denom : good D := by decide +kernel
theorem axes : ∀ i : Index, fits (V (some i)) 2000 (2*Ordinary.center i) := by decide +kernel
theorem slopes : ∀ i : Dir, fits (G i) (10^18) (coordinate Numeric.G i) := by decide +kernel

theorem ratio (h : Inside t) {v : Jet} {s m : ℤ} {r : R}
    (ok : fits v s m) (hr : ev t v = ev t D * r) : |(s:R)*r - (m:R)| ≤ 1 := by
  have l := pos h _ ok.1
  have u := pos h _ ok.2
  simp only [ev_sub,ev_mul,factor_ev,hr,Int.cast_add,Int.cast_sub,Int.cast_one] at l u
  rw [abs_le]
  have z := pos h _ denom
  constructor <;> apply (mul_le_mul_iff_right₀ z).mp <;> linarith only [l,u]

def rate : Jet := 12*(X*X)*E
theorem rate_bounds :
    good rate ∧ good (100*D-rate) ∧ good (22201*rate-1000000*D) := by decide +kernel

theorem inside_scale {τ x : R} (h : Inside t) (xt : 0 ≤ x) (tt : 0 ≤ τ)
    (scale : 12*t^2*ev t E*τ^2 = ev t D*(x*x)) :
    x ≤ 10*τ ∧ 1000*τ ≤ 149*x := by
  have l := pos h _ rate_bounds.2.1
  have u := pos h _ rate_bounds.2.2
  have z := pos h _ rate_bounds.1
  simp only [ev_sub,ev_mul] at l u
  rw [ev_num t 100] at l
  rw [ev_num t 22201,ev_num t 1000000] at u
  have eq : ev t rate*τ^2 = ev t D*x^2 := by
    rw [rate,ev_mul,ev_mul,ev_mul,ev_X,ev_num,pow_two x]
    rw [pow_two t] at scale
    exact scale
  have h1 := mul_nonneg l.le (sq_nonneg x)
  have h2 := mul_nonneg u.le (sq_nonneg x)
  constructor
  · by_contra fail
    have k : 0 < x-10*τ := by linarith only [fail]
    have w : 0 < x+10*τ := by linarith only [k,tt]
    have j := mul_pos z (mul_pos k w)
    linarith only [j,h1,eq]
  · by_contra fail
    have k : 0 < 1000*τ-149*x := by linarith only [fail]
    have w : 0 < 1000*τ+149*x := by linarith only [k,xt]
    have j := mul_pos z (mul_pos k w)
    linarith only [j,h2,eq]
end Tube

/-!
We do not import the real numbers. IVT is the intermediate value
principle for the displayed sextic over the ambient ordered field.
-/
open ExactRay ExactRay.Jet
namespace Tube

def point (x : ℤ) : List ℤ → ℤ × ℤ
  | [] => (1,0)
  | c::cs =>
    let b := point x cs
    (d*b.1, d*b.1*c+x*b.2)

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {t : R}

lemma point_eval {x : ℤ} (hx : (d:R)*t = (x:R)) (cs : List ℤ) :
    0 < ((point x cs).1:R) ∧ ((point x cs).2:R) = ((point x cs).1:R)*eval t cs := by
  induction cs with
  | nil => simp [point,eval]
  | cons c cs ih =>
    simp only [point,eval,Int.cast_add,Int.cast_mul]
    refine ⟨mul_pos dp ih.1,?_⟩
    rw [ih.2,← hx]
    ring

def IVT (R : Type) [Field R] [LinearOrder R] : Prop :=
  ∀ l u : R, l ≤ u → ev l P ≤ 0 → 0 ≤ ev u P → ∃ t, l ≤ t ∧ t ≤ u ∧ ev t P = 0

lemma point_sign : (point a P.val).2 < 0 ∧ 0 < (point (a+1) P.val).2 := by decide +kernel

theorem has_root (iv : IVT R) : ∃ t : R, Inside t ∧ ev t P = 0 := by
  let l := (a:R)/(d:R)
  let u := ((a:R)+1)/(d:R)
  have pd := dp (R:=R)
  have hl : (d:R)*l = (a:R) := mul_div_cancel₀ _ pd.ne'
  have hu : (d:R)*u = ((a+1:ℤ):R) := by
    rw [Int.cast_add,Int.cast_one]
    exact mul_div_cancel₀ _ pd.ne'
  have h := point_eval hl P.val
  have g := point_eval hu P.val
  have y : ((point a P.val).2:R) < 0 := by exact_mod_cast point_sign.1
  have z : 0 < ((point (a+1) P.val).2:R) := by exact_mod_cast point_sign.2
  rw [h.2] at y
  rw [g.2] at z
  rw [Int.cast_add,Int.cast_one] at hu
  have lu : l ≤ u := by
    apply (mul_le_mul_iff_right₀ pd).mp
    rw [hl,hu]
    linarith
  have h1 : ev l P ≤ 0 := by
    apply (mul_le_mul_iff_right₀ h.1).mp
    rw [mul_zero]
    exact y.le
  have h2 : 0 ≤ ev u P := by
    apply (mul_le_mul_iff_right₀ g.1).mp
    rw [mul_zero]
    exact z.le
  obtain ⟨t,t1,t2,j⟩ := iv l u lu h1 h2
  exact ⟨t,⟨hl.symm.le.trans (mul_le_mul_of_nonneg_left t1 pd.le),
    (mul_le_mul_of_nonneg_left t2 pd.le).trans hu.le⟩,j⟩
end Tube
