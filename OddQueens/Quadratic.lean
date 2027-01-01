module

public import OddQueens.Counting
public import OddQueens.Derivatives
public import OddQueens.Scalars

@[expose] public section

/-!
We use the polar difference of 4F. A double sum over ordered pairs
matches FixedBox.qc, including its diagonal correction.
-/
open Finset FixedBox
namespace RayProof
abbrev Vec (R : Type) := Dir → R
variable {R : Type} [Field R]
def f (w : Bool) (x : Vec R) : R :=
  let h := x (some 0)
  let a := x (some 1)
  let b := x (some 2)
  let c := x (some 3)
  let m := x (some 4)
  let l := x (some 5)
  let r := x (some 6)
  let i := x (some 7)
  let j := x (some 8)
  let g := x none
  let s := g-h-3*a+2*b-3*c-2*l+3*m-2*r
  let u := b-h
  let e := h+b-s
  let k := m+u+i+j
  let z := -2*(h^2+a^2+b^2+c^2)-s^2
  if w then
    z-l^2-2*r^2+4*(h*a+c*s-a*m+h*r-b*l)+2*s*l+
      2*(-(u+i)^2+(u-j)^2-(u-k)^2)
  else
    z-2*l^2-r^2+4*(h*c+a*s-c*m+h*l-b*r)+2*s*r+
      2*(k^2-j^2)-(k-e)^2

def times (a : R) (x : Vec R) : Vec R := fun j => a*x j
def pol (w : Bool) (x y : Vec R) : R := f w (x+y)-f w x-f w y

lemma psymm (w : Bool) (x y : Vec R) : pol w x y = pol w y x := by
  unfold pol
  rw [add_comm x y]
  ring

set_option maxHeartbeats 4000000 in
lemma fscale (w : Bool) (a : R) (x : Vec R) :
    f w (times a x) = a^2*f w x := by
  cases w <;> simp only [f,times, Bool.false_eq_true,↓reduceIte] <;> ring

set_option maxHeartbeats 6000000 in
lemma pstep (w : Bool) (a : R) (x y z : Vec R) :
    pol w x (times a y + z) = a*pol w x y + pol w x z := by
  cases w <;> simp only [pol,f,times,Pi.add_apply,Bool.false_eq_true,↓reduceIte] <;> ring

lemma pzero (w : Bool) (x : Vec R) : pol w x 0 = 0 := by
  have H := pstep w 1 x 0 0
  have h : times (1:R) 0 = 0 := by funext j; simp [times]
  rw [h,add_zero,one_mul] at H
  exact (add_left_cancel (show pol w x 0 + pol w x 0 = pol w x 0 + 0 by rw [← H,add_zero]))

lemma pscale (w : Bool) (a : R) (x y : Vec R) : pol w x (times a y) = a*pol w x y := by
  simpa only [add_zero,pzero] using pstep w a x y 0

def mix (e : Vec R) (V : Dir → Vec R) : Vec R := fun j => ∑ i, e i*V i j
lemma psum (w : Bool) (x : Vec R) (e : Vec R) (V : Dir → Vec R) :
    pol w x (mix e V) = ∑ i, e i*pol w x (V i) := by
  unfold mix
  generalize (univ : Finset Dir) = t
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact pzero w x
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact (pstep w (e a) x (V a) (fun j => ∑ i ∈ s, e i*V i j)).trans
      (congrArg (fun r => e a*pol w x (V a) + r) ih)

lemma pdiag (w : Bool) (x : Vec R) : pol w x x = 2*f w x := by
  have h : x+x = times 2 x := by funext j; simp [times,two_mul]
  rw [pol,h,fscale]
  ring

lemma combine (w : Bool) (e : Vec R) (V : Dir → Vec R) :
    (∑ i, ∑ j, pol w (V i) (V j)*e i*e j) = 2*f w (mix e V) := by
  rw [← pdiag,psum]
  refine sum_congr rfl fun i _ => ?_
  rw [psymm,psum,mul_sum]
  exact sum_congr rfl fun j _ => by ring

end RayProof

open Finset FixedBox Numeric
namespace RayProof
variable {R : Type} [Field R]

def liftRow (R : Type) [Field R] (x : Row) : Vec R := fun j => (coordinate x j : R)

lemma castF (w : Bool) (x : Row) : (four w x:R) = f w (liftRow R x) := by
  have E : ∀ j : Dir, liftRow R x j =
      (match j with
       | none => (x.g:R)
       | some k => (comp x k:R)) := by intro j; cases j <;> rfl
  cases w <;> simp only [four,f,E,Bool.false_eq_true,↓reduceIte,
    Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] <;> rfl

lemma castAdd (x y : Row) : liftRow R (Numeric.add x y) = liftRow R x + liftRow R y := by
  have h : ∀ j : Dir, coordinate (Numeric.add x y) j = coordinate x j + coordinate y j := by
    intro j
    cases j with
    | none => rfl
    | some j =>
      have : ∀ j : Index, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by decide +kernel
      rcases this j with h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  funext j
  simp only [liftRow,Pi.add_apply,h,Int.cast_add]

lemma castPol (w : Bool) (x y : Row) :
    ((four w (Numeric.add x y)-four w x-four w y:ℤ):R) =
    pol w (liftRow R x) (liftRow R y) := by
  simp only [pol,Int.cast_sub,castF,castAdd]

def half (R : Type) [Field R] (i : Dir) : Vec R :=
  times (1/(2*(S:R))) (liftRow R (vrow i))

variable [LinearOrder R] [IsStrictOrderedRing R]

lemma spos : (0:R) < (S:R) := by
  exact_mod_cast (show (0:ℤ) < S by decide +kernel)

lemma coeff_scale (w : Bool) (i j : Dir) :
    2*coeff R w i j = (1/(2*(S:R)))^2 * (qc w i j:R) := by
  have hp := spos (R:=R)
  have h : (8:R)*(S:R)^2 ≠ 0 := ne_of_gt (by
    exact_mod_cast (show (0:ℤ) < 8*S^2 by decide +kernel))
  have g : (2*(S:R))^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by exact_mod_cast (show (2:ℕ) ≠ 0 by decide)) hp.ne')
  rw [coeff,← mul_div_assoc,div_pow,div_mul_eq_mul_div,div_eq_div_iff h g]
  ring

lemma pair_le (w : Bool) (i j : Dir) (e : Vec R) :
    2*(coeff R w i j*e i*e j) ≤ pol w (half R i) (half R j)*e i*e j := by
  rw [half,half,pscale,psymm,pscale,psymm,← castPol,← mul_assoc,← mul_assoc,coeff_scale]
  by_cases h : i=j
  · subst j
    let a := 1/(2*(S:R))
    let c := four w (Numeric.add (vrow i) (vrow i)) - four w (vrow i) - four w (vrow i)
    let d := 2*max 0 (four w (vrow i))
    have hd : (0:R) ≤ (d:R) := by
      exact_mod_cast (show (0:ℤ) ≤ d by unfold d; omega)
    have hc : qc w i i = c-d := by simp only [qc,ite_true,c,d]
    rw [hc,Int.cast_sub]
    change a^2*((c:R)-(d:R))*e i*e i ≤ a*(a*(c:R))*e i*e i
    have nonneg := mul_nonneg (mul_nonneg (sq_nonneg a) hd) (sq_nonneg (e i))
    linarith only [nonneg]
  · simp only [qc,ite_eq_right h,sub_zero]
    exact le_of_eq (by ring)

theorem quad_lower (w : Bool) (e : Vec R) :
    quad (coeff R w) e ≤ f w (mix e (half R)) := by
  have h : 2*quad (coeff R w) e ≤ 2*f w (mix e (half R)) := by
    rw [← combine,quad,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    exact sum_le_sum fun j _ => pair_le w i j e
  linarith only [h]
end RayProof

open Finset FixedBox Numeric Ordinary
namespace RayProof
variable {R : Type} [Field R]

lemma split_sum (b : Dir → R) :
    (∑ i, b i) = b none + ∑ i : Index, b (some i) := by
  let c : Index ↪ Dir := ⟨some,fun _ _ h => Option.some.inj h⟩
  have E : (univ : Finset Dir) = insert none (univ.map c) := by
    ext i
    cases i with
    | none => simp [c]
    | some i => simp [c]; exact ⟨i,rfl⟩
  have h : none ∉ univ.map c := by simp [c]
  rw [E,sum_insert h,sum_map]
  rfl

lemma gcoord : ∀ i : Dir, coordinate (vrow i) none =
    if i = none then S else 0 := by decide +kernel
lemma colcoord : ∀ i j : Index, coordinate (vrow (some i)) (some j) = S * mat i j := by
  decide +kernel

lemma integer_coordinate (n : ℕ) (u : Index → ℤ) (j : Index) :
    coordinate (scaled n (decode n u)) (some j) = 12*u j + offset n j := by
  have ix : ∀ j : Index, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by decide +kernel
  rcases ix j with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp [coordinate,comp,scaled,decode,offset] <;> omega

variable [LinearOrder R] [IsStrictOrderedRing R]
lemma half_id : (2*(S:R))*(1/(2*(S:R))) = 1 := by
  have p := spos (R:=R)
  have h : (0:R) < 2*(S:R) := by linarith only [p]
  exact mul_one_div_cancel (ne_of_gt h)

lemma mix_id (e : Vec R) (j : Dir) :
    2*(S:R)*mix e (half R) j = ∑ i, e i*(coordinate (vrow i) j:R) := by
  rw [mix,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [half,times,liftRow]
  calc
    _ = (2*(S:R)*(1/(2*(S:R))))*(e i*(coordinate (vrow i) j:R)) := by ring
    _ = _ := by rw [half_id,one_mul]

lemma mix_g {e : Vec R} (h : e none = 1) : 2*mix e (half R) none = 1 := by
  have t := mix_id e none
  rw [split_sum] at t
  simp only [gcoord,h,ite_true,reduceCtorEq,ite_false,Int.cast_zero,mul_zero,
    sum_const_zero,add_zero,one_mul] at t
  apply mul_left_cancel₀ (spos (R:=R)).ne'
  rw [mul_one,← mul_assoc,mul_comm (S:R) (2:R)]
  exact t

lemma mix_col {e : Vec R} (h : e none = 1) (j : Index) :
    2*mix e (half R) (some j) =
    (comp shift j:R)/(S:R) + ∑ i, e (some i)*(mat i j:R) := by
  have t := mix_id e (some j)
  rw [split_sum,h,one_mul] at t
  change _ = (comp shift j:R) + _ at t
  simp only [colcoord,Int.cast_mul] at t
  apply mul_right_cancel₀ (spos (R:=R)).ne'
  rw [add_mul,div_mul_cancel₀ _ (spos (R:=R)).ne',sum_mul, mul_right_comm,t]
  exact congrArg (fun x => (comp shift j:R) + x) (sum_congr rfl fun _ _ => by ring)

theorem displacement {n : ℕ} (u : Index → ℤ) (r e : Vec R) (t : R)
    (r0 : r none = 0) (h : e none = 1)
    (motion : Motion n (fun j => t*r (some j)) u e) :
    liftRow R (scaled n (decode n u)) = times 12 (times t r + mix e (half R)) := by
  funext j
  cases j with
  | none =>
    have H := mix_g h
    change ((6:ℤ):R) = 12*(t*r none+mix e (half R) none)
    rw [r0,Int.cast_ofNat]
    linarith only [H]
  | some j =>
    have H := (motion j).trans (mix_col h j).symm
    rw [phase] at H
    simp only [liftRow,integer_coordinate,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      times,Pi.add_apply]
    linarith only [H]
end RayProof

/-!
Scalar data at the ray. No statements about arbitrary placements,
rounded vectors or optimality appear in the hypotheses on f and pol.
-/
open Finset FixedBox Numeric Ordinary OddQueens.Model
namespace RayProof
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {r g e : Vec R} {x τ T κ : R} {q : Bool → R}

def mainPart (w : Bool) (n : ℕ) (R : Type) [Field R] :=
  if w then 84*(n:R)^2+24*(n:R) else 84*(n:R)^2-24*(n:R)
def result (w : Bool) (n : ℕ) (z : Cuts) := if w then floorW n z else floorB n z

def Constants (n : ℕ) (τ T κ : R) (r : Vec R) : Prop :=
  ∀ w, mainPart w n R + 144*τ^2*f w r = 576*(T+κ*τ)

def Derivatives (κ : R) (q : Bool → R) (r g : Vec R) : Prop :=
  ∀ w i, pol w r (half R i) =
    2*q w*directional g i - (if i=none then 4*κ else 0)

def SmallSlope (τ x : R) (q : Bool → R) : Prop :=
  ∀ w, |2000*τ*q w| ≤ 172*x

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma along (der : Derivatives κ q r g) (h : e none = 1) (w : Bool) :
    pol w r (mix e (half R)) = 2*q w*lin (directional g) e - 4*κ := by
  rw [psum]
  have term (i : Dir) : e i * pol w r (half R i) =
      2*q w*(directional g i*e i) - if i = none then 4*κ else 0 := by
    rw [der]
    by_cases hi : i=none
    · simp only [hi,h,ite_true,one_mul,mul_one]
    · simp only [ite_eq_right hi,sub_zero]
      ring
  simp only [term,sum_sub_distrib,← mul_sum,lin]
  simp

lemma signed (hs : SmallSlope τ x q) (w : Bool) (l : R) :
    -(172*x*|l|) ≤ 2000*τ*q w*l := by
  have t := mul_le_mul_of_nonneg_right (hs w) (abs_nonneg l)
  rw [← abs_mul] at t
  exact (abs_le.mp t).1

lemma floor_lower (w : Bool) (n : ℕ) (z : Cuts) :
    mainPart w n R + f w (liftRow R (scaled n z)) ≤ (result w n z:R) := by
  cases w <;> simp only [result,mainPart,Bool.false_eq_true,↓reduceIte,floorB,floorW,
    Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,castF] <;>
    linarith

lemma expand (w : Bool) (τ : R) (r y : Vec R) :
    f w (times 12 (times τ r+y)) =
    144*(τ^2*f w r + f w y + τ*pol w r y) := by
  have E := pscale w τ y r
  rw [psymm w y (times τ r),psymm w y r,pol,fscale] at E
  rw [fscale]
  linarith only [E]

lemma one_color (w : Bool) (constant : Constants n τ T κ r)
    (der : Derivatives κ q r g) (small : SmallSlope τ x q)
    (r0 : r none = 0) (u : Index → ℤ) (h : e none = 1)
    (motion : Motion n (fun j => τ*r (some j)) u e) :
    144*(1000*(4*T+quad (coeff R w) e)-172*x*|lin (directional g) e|) ≤
      1000*(result w n (decode n u):R) := by
  have L := floor_lower (R:=R) w n (decode n u)
  rw [displacement u r e τ r0 h motion,expand,along der h] at L
  linarith only [L,constant w,quad_lower w e, signed small w (lin (directional g) e)]

/-- Taylor is derived for all nine integers simultaneously and every
signed rounding error. The equation of motion alone is enough. -/
theorem taylor_of_ray (constant : Constants n τ T κ r)
    (der : Derivatives κ q r g) (small : SmallSlope τ x q) (r0 : r none = 0) :
    Taylor n x T (fun j => τ*r (some j)) g := by
  intro u e h _ hm
  exact ⟨one_color true constant der small r0 u h hm,
         one_color false constant der small r0 u h hm⟩

theorem lower_of_ray (odd : n % 2 = 1) (big : 5*10^28 ≤ n)
    (pos : 0 ≤ x) (sq : x*x = (n:R)) (lo : x ≤ 10*τ) (hi : τ ≤ x)
    (ray : AxisBounds (fun j => r (some j))) (hg : Enclosed g)
    (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1)
    (constant : Constants n τ T κ r) (der : Derivatives κ q r g)
    (small : SmallSlope τ x q) (r0 : r none = 0) :
    let h : R := 16600 + 31*x/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ x :=
  analytic_lower odd big pos sq lo hi ray hg nearest (taylor_of_ray constant der small r0)
end RayProof

/-!
From a root and scalar normalizations to the hypotheses of taylor_of_ray.
We use coordinate directions for the polynomial certificates, then
change basis only once. The initial local basis is not assumed orthogonal.
-/
open Finset FixedBox Numeric ExactRay.Jet
namespace RayProof
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {r g : Vec R} {t τ T κ x : R} {q : Bool → R}

def basis (i : Dir) : Vec R := fun j => if i=j then 1 else 0
omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma basis_eq (v : Vec R) : mix v basis = v := by
  funext j
  simp [mix,basis]

theorem on_grid
    (units : ∀ w i, pol w r (basis i) = 4*q w*g i - 8*κ*basis i none) :
    Derivatives κ q r g := by
  intro w i
  rw [half,pscale]
  have z : pol w r (liftRow R (vrow i)) =
      4*q w*(∑ j, g j*(coordinate (vrow i) j:R)) -
      8*κ*(coordinate (vrow i) none:R) := by
    conv => lhs; arg 3; rw [← basis_eq (liftRow R (vrow i))]
    rw [psum,mul_sum]
    simp only [units,liftRow,mul_sub,sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · simp [basis,mul_ite]
      ring
  rw [z,gcoord,directional]
  have nz := (spos (R:=R)).ne'
  apply mul_left_cancel₀ (show (2:R)*(S:R) ≠ 0 from mul_ne_zero (by
    exact_mod_cast (show (2:ℕ) ≠ 0 by decide)) nz)
  rw [← mul_assoc,half_id,one_mul,mul_sub]
  have aux (a b : R) : 2*(S:R)*(2*a*(b/(S:R))) = 4*a*b := by
    rw [show 2*(S:R)*(2*a*(b/(S:R))) = 4*a*((b/(S:R))*(S:R)) by ring,
      div_mul_cancel₀ _ nz]
  rw [aux]
  by_cases h : i=none <;> simp only [h,ite_true,ite_false,Int.cast_zero] <;> ring

structure RootData (n : ℕ) (t τ T κ : R) (q : Bool → R) (r g : Vec R) : Prop where
  root : ev t ExactRay.P = 0
  regular : t ≠ 0
  nz : ev t ExactRay.D ≠ 0
  axis : (fun i => ev t (ExactRay.V i)) = times (ev t ExactRay.D) r
  gradient : ∀ i, ev t (ExactRay.G i) = ev t ExactRay.D * g i
  scale : 12*t^2*ev t ExactRay.E*τ^2 = ev t ExactRay.D*(n:R)
  level : t*(576*(T+κ*τ)-84*(n:R)^2) = -24*(n:R)
  loss : 2*ev t ExactRay.D*κ = -(t*t-1)*ev t ExactRay.K
  white : 2*t*q true=t+1
  black : 2*t*q false=1-t

namespace RootData
variable (data : RootData n t τ T κ q r g)
include data

theorem constants : Constants n τ T κ r := by
  have inj (a b : R) (h : ev t ExactRay.D*(ev t ExactRay.D*(t*a)) =
      ev t ExactRay.D*(ev t ExactRay.D*(t*b))) : a=b :=
    mul_left_cancel₀ data.regular (mul_left_cancel₀ data.nz (mul_left_cancel₀ data.nz h))
  have w := ExactRay.white_ray t data.root
  have b := ExactRay.black_ray t data.root
  change f true (fun j => ev t (ExactRay.V j)) + _ = 0 at w
  change f false (fun j => ev t (ExactRay.V j)) + _ = 0 at b
  rw [data.axis,fscale] at w b
  have w' := ExactRay.constant (ε := (1:R)) (c := f true r) (E := ev t ExactRay.E) inj (by simpa only [one_mul] using w)
    data.scale data.level
  have b' := ExactRay.constant (ε := (-1:R)) (c := f false r) (E := ev t ExactRay.E) inj (by simpa only [neg_one_mul] using b)
    data.scale data.level
  intro c
  cases c <;> simp only [mainPart,Bool.false_eq_true,↓reduceIte] <;> linarith only [w',b']

theorem derivatives : Derivatives κ q r g := by
  apply on_grid
  intro w i
  have inj (a b : R) (h : 2*t*ev t ExactRay.D*a=2*t*ev t ExactRay.D*b) : a=b :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by
      exact_mod_cast (show (2:ℕ) ≠ 0 by decide)) data.regular) data.nz) h
  have diff := ExactRay.gradient t i
  have weight := ExactRay.weighted t data.root i
  let V : Vec R := fun j => ev t (ExactRay.V j)
  change pol true V (basis i) - pol false V (basis i) = 4*ev t (ExactRay.G i) at diff
  change (t-1)*pol true V (basis i)+(t+1)*pol false V (basis i) =
    8*t*(t*t-1)*ev t ExactRay.K*basis i none at weight
  have id (c : Bool) : pol c V (basis i) = ev t ExactRay.D * pol c r (basis i) := by
    unfold V
    rw [data.axis,psymm,pscale,psymm]
  rw [id,id,data.gradient] at diff
  rw [id,id] at weight
  have both := ExactRay.prices inj diff weight data.loss data.white data.black
  cases w
  · exact both.2
  · exact both.1
end RootData
end RayProof
