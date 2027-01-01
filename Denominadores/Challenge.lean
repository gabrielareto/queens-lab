module
public import Std
@[expose] public section

namespace RiderVertices

open Lean.Grind

abbrev Point := Int × Int
abbrev Placement (q : Nat) := Fin q → Point

variable {q : Nat}

/-- The line parallel to v is specified by the determinant b*x - a*y,
where v = (a,b). -/
def line {A : Type} [IntModule A] (v : Point) (p : A × A) : A :=
  v.2 • p.1 - v.1 • p.2

/-- All active constraints at placement P with upper boundary d. In the competing
configuration X the lower boundary is zero and the upper boundary is u.
No board inequalities are imposed on the competitor. -/
structure Active (M : List Point) {B : Type} [IntModule B] (P : Fin q → B × B) (d : B)
    {A : Type} [IntModule A] (u : A) (X : Fin q → A × A) : Prop where
  left   : ∀ i, (P i).1 = 0 → (X i).1 = 0
  right  : ∀ i, (P i).1 = d → (X i).1 = u
  bottom : ∀ i, (P i).2 = 0 → (X i).2 = 0
  top    : ∀ i, (P i).2 = d → (X i).2 = u
  attack : ∀ v, v ∈ M → ∀ i j, i ≠ j →
    line v (P i) = line v (P j) → line v (X i) = line v (X j)

/-- Scaling the arbitrary solution X by d recovers the table scaled by u. -/
def Isolated (M : List Point) (P : Placement q) (d : Int) : Prop :=
  ∀ (A : Type) [IntModule A] [NoNatZeroDivisors A] (u : A) (X : Fin q → A × A), Active M P d u X →
    ∀ i, d • (X i).1 = (P i).1 • u ∧ d • (X i).2 = (P i).2 • u

/-- The multiplier m makes every coordinate of P / d integral. -/
def Clears (P : Placement q) (d m : Int) : Prop :=
  ∀ i, d ∣ m * (P i).1 ∧ d ∣ m * (P i).2

structure IsVertex (M : List Point) (P : Placement q) (d : Int) : Prop where
  positive : 0 < d
  inside : ∀ i, 0 ≤ (P i).1 ∧ (P i).1 ≤ d ∧ 0 ≤ (P i).2 ∧ (P i).2 ≤ d
  distinct : ∀ i j, P i = P j → i = j
  denominator : ∀ m : Int, Clears P d m ↔ d ∣ m
  isolated : Isolated M P d

section UnitBoard
open Std
attribute [local instance] Ring.intCast

variable (K : Type) [Field K]

/-- Divide every numerator by d in K. -/
def normalize (P : Placement q) (d : Int) : Fin q → K × K :=
  fun i => (((P i).1 : K) / d, ((P i).2 : K) / d)

variable {K} [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Direct statement on a unit board over an ordered field with any number
of labels. An integer multiple of a coordinate is integral if it is equal
to the image in the field of some integer. -/
structure UnitVertex (M : List Point) (W : Fin q → K × K) (d : Int) : Prop where
  positive : 0 < d
  inside : ∀ i, 0 ≤ (W i).1 ∧ (W i).1 ≤ 1 ∧ 0 ≤ (W i).2 ∧ (W i).2 ≤ 1
  distinct : ∀ i j, W i = W j → i = j
  denominator : ∀ m : Int, (∀ i,
    (∃ a : Int, (m : K) * (W i).1 = (a : K)) ∧
    (∃ b : Int, (m : K) * (W i).2 = (b : K))) ↔ d ∣ m
  isolated : ∀ X : Fin q → K × K, Active M W 1 1 X → X = W

variable {P : Placement q} {M : List Point} {d : Int}
theorem IsVertex.unitBoard (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
    (h : IsVertex M P d) : UnitVertex M (normalize K P d) d := by sorry

end UnitBoard
def rider : List Point := [(1,0), (1,1), (2,1), (3,2)]
def trident : List Point := [(0,1), (1,1), (-1,1)]
def semiqueen : List Point := [(1,0), (0,1), (-1,1)]

def rider4 : Placement 4 :=
  [(0,0), (8,4), (2,0), (8,3)].get

def trident7 : Placement 7 :=
  [(0,0), (8,0), (4,4), (4,0), (2,2), (2,0), (1,1)].get

def semiqueen10 : Placement 10 :=
  [(0,4), (2,2), (4,0), (1,5), (2,4),
   (4,2), (0,9), (4,5), (0,5), (1,4)].get

def semiqueen12 : Placement 12 :=
  [(0,4), (1,3), (2,2), (1,4), (2,3), (5,0),
   (0,14), (5,9), (0,2), (2,0), (0,9), (5,4)].get

/-- Integer consequences of uniqueness of the active equations. -/
def IntRigid (M : List Point) (P : Placement q) (d : Int) : Prop :=
  ∀ (u : Int) (X : Placement q), Active M P d u X →
    ∀ i, d * (X i).1 = (P i).1 * u ∧ d * (X i).2 = (P i).2 * u

/-- A common rational scale and independent translations of the two axes.
The coefficient b of the integral copy may even vanish. -/
def Similar (P B : Placement q) : Prop :=
  ∃ a b c e : Int, a ≠ 0 ∧ ∀ i,
    a * (P i).1 = b * (B i).1 + c ∧
    a * (P i).2 = b * (B i).2 + e

/-- All signed coordinate differences are bounded, in both index orders. -/
def SpanLE (B : Placement q) (L : Int) : Prop :=
  ∀ i j, (B i).1 - (B j).1 ≤ L ∧ (B i).2 - (B j).2 ≤ L

theorem span_bound {M : List Point} {P B : Placement q} {d L : Int}
    (hd : 0 < d) (hi : IntRigid M P d)
    (hc : ∀ m : Int, Clears P d m ↔ d ∣ m) (hL : 1 ≤ L)
    (hB : SpanLE B L) (hs : Similar P B) : d ≤ L := by sorry

def det (u v : Point) := u.1*v.2 - u.2*v.1
def mulPt (a : Int) (p : Point) : Point := (a*p.1,a*p.2)

def fib : Nat → Nat
 | 0 => 1
 | 1 => 1
 | n+2 => fib (n+1) + fib n

/-- Proposition 5.3, label i counted starting at 1. -/
def rectPoint (i : Nat) : Point :=
 let f : Int := fib (i/2)
 let h : Int := fib (i/2 - 1)
 if i = 1 then (1,0) else
 match i % 4 with
 | 0 => (f,0)
 | 1 => (f,h)
 | 2 => (0,f)
 | _ => (h,f)

/-- Three sides summing to zero, in the order of the three basic moves. -/
def sides (u v w : Point) : Fin 3 → Point :=
  [mulPt (det v w) u, mulPt (det w u) v, mulPt (det u v) w].get

def T := sides (0,1) (1,1) (-1,1)
def S := sides (1,0) (0,1) (-1,1)

def image (q : Nat) (A : Fin 3 → Point) (j k : Fin 3) : Placement q :=
 fun i =>
   let z := rectPoint (i.val+1)
   (z.1*(A j).1 - z.2*(A k).1, z.1*(A j).2 - z.2*(A k).2)

def Golden {q : Nat} (A : Fin 3 → Point) (P : Placement q) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧ Similar P (image q A j k)

/-- Twisted Fibonacci spiral. A,B,C,D stand for the first four directions
    in the chosen order. The labels in the original definition start at 1. -/
def runs (u p r : Point) : Prop :=
  u.1*(p.2-r.2) = u.2*(p.1-r.1)

instance (u p r : Point) : Decidable (runs u p r) := by unfold runs; infer_instance

def Twist (A B C D : Point) (P : Placement 4) : Prop :=
  runs B (P 1) (P 0) ∧ runs A (P 2) (P 1) ∧ runs B (P 3) (P 2) ∧
  runs C (P 2) (P 0) ∧ runs D (P 3) (P 0)

def moves4 : Fin 4 → Point := [(1,0),(1,1),(2,1),(3,2)].get

def order4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Twisted (P : Placement 4) : Prop :=
  ∃ a b c d : Fin 4, order4 a b c d ∧
   Twist (moves4 a) (moves4 b) (moves4 c) (moves4 d) P
def halving (r q : Nat) : Placement q := fun i =>
  if i.val = 0 then (0,0)
  else if i.val ≤ r then ((2:Int)^(i.val-1), (2:Int)^(i.val-1))
  else ((2:Int)^(2*r+1-i.val), 0)
open Lean.Grind Std
set_option autoImplicit false
variable {q : Nat}

/-- A necessary condition only. It also permits coincidences and ignores box inequalities. -/
def Candidate (M : List Point) (P : Placement q) (d : Int) : Prop :=
  0 < d ∧ IntRigid M P d ∧ ∀ m, Clears P d m ↔ d ∣ m

section
attribute [local instance] Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {P : Placement q} {M : List Point} {d : Int}

theorem candidate_of_unit (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (hd : 0 < d)
    (hu : ∀ X : Fin q → K × K, Active M (normalize K P d) 1 1 X → X = normalize K P d)
    (he : ∀ m : Int, (∀ i,
       (∃ a : Int, (m : K) * (normalize K P d i).1 = (a : K)) ∧
       (∃ b : Int, (m : K) * (normalize K P d i).2 = (b : K))) ↔ d ∣ m) :
    Candidate M P d := by sorry

end
theorem golden_bound {M : List Point} {P : Placement q} {d L : Int}
    {A : Fin 3 → Point} (h : Candidate M P d) (hg : Golden A P) (hl : 1 ≤ L)
    (hs : ∀ j k : Fin 3, j ≠ k → SpanLE (image q A j k) L) : d ≤ L := by sorry

theorem trident_gap :
    IsVertex trident trident7 8 ∧ (fib 5 : Int) - 1 = 7 ∧
    ∀ (P : Placement 7) d, Candidate trident P d → Golden T P → d ≤ 7 ∧ d < 8 := by sorry

theorem semiqueen_gap :
    IsVertex semiqueen semiqueen10 9 ∧ fib 5 = 8 ∧
    ∀ (P : Placement 10) d, Candidate semiqueen P d → Golden S P → d ≤ 8 ∧ d < 9 := by sorry

theorem semiqueen12_gap :
    IsVertex semiqueen semiqueen12 14 ∧ fib 6 = 13 ∧
    ∀ (P : Placement 12) d, Candidate semiqueen P d → Golden S P → d ≤ 13 ∧ d < 14 := by sorry

theorem rider_gap :
    IsVertex rider rider4 8 ∧
    ∀ (P : Placement 4) d, Candidate rider P d → Twisted P → d ≤ 7 ∧ d < 8 := by sorry

theorem odd_counterexamples (r : Nat) (hr : 3 ≤ r) :
    IsVertex trident (halving r (2*r+1)) ((2:Int)^r) ∧
    (fib (r+2) : Int) - 1 < (2:Int)^r := by sorry

theorem even_counterexamples (r : Nat) (hr : 4 ≤ r) :
    IsVertex trident (halving r (2*r+2)) ((2:Int)^r) ∧
    2*(fib (r+1) : Int) - 1 < (2:Int)^r := by sorry

end RiderVertices
