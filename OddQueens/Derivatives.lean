module

public import OddQueens.Polynomial

@[expose] public section

namespace ExactRay
open Jet
variable {R : Type} [Lean.Grind.CommRing R]
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
section Direction
variable {A : Type} [Add A] [Sub A] [Neg A] [Mul A] [OfNat A 2] [OfNat A 3] [OfNat A 4]
def sc (x : Coord → A) := x none-x (some 0)-3*x (some 1)+2*x (some 2)-
    3*x (some 3)-2*x (some 5)+3*x (some 4)-2*x (some 6)
def uu (x : Coord → A) := x (some 2)-x (some 0)
def ee (x : Coord → A) := x (some 0)+x (some 2)-sc x
def kk (x : Coord → A) := x (some 4)+uu x+x (some 7)+x (some 8)
def bil (w : Bool) (x y : Coord → A) :=
  let h := some (0:Fin 9)
  let a := some (1:Fin 9)
  let b := some (2:Fin 9)
  let c := some (3:Fin 9)
  let l := some (5:Fin 9)
  let r := some (6:Fin 9)
  let i := some (7:Fin 9)
  let j := some (8:Fin 9)
  let m := some (4:Fin 9)
  let cross := fun k t => y k*x t+y t*x k
  let z := -4*(y h*x h+y a*x a+y b*x b+y c*x c)-2*sc y*sc x
  if w then
    z-2*y l*x l-4*y r*x r+
    4*(cross h a+(y c*sc x+sc y*x c)-cross a m+cross h r-cross b l)+
    2*(sc y*x l+y l*sc x)+
    4*(-(uu y+y i)*(uu x+x i)+(uu y-y j)*(uu x-x j)-(uu y-kk y)*(uu x-kk x))
  else
    z-4*y l*x l-2*y r*x r+
    4*(cross h c+(y a*sc x+sc y*x a)-cross c m+cross h l-cross b r)+
    2*(sc y*x r+y r*sc x)+
    4*(kk y*kk x-y j*x j)-2*(kk y-ee y)*(kk x-ee x)
end Direction

theorem pol_bil (b : Bool) (x y : Coord → R) :
    bil b x y = polar b x y := by
  cases b <;> simp only [bil,ee,kk,uu,sc,polar,f,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem ev_bil (t : R) (b : Bool) (x : Coord → Jet) (i : Coord) :
    ev t (bil b x (unit i)) = polar b (fun j => ev t (x j)) (unit i) := by
  rw [← pol_bil]
  cases b <;> simp only [bil,ee,kk,uu,sc,Bool.false_eq_true,ite_false,ite_true,
    ev_add,ev_mul,ev_num t 2,ev_num t 3,ev_num t 4,ev_neg,ev_sub,ev_unit]

def delta (i : Coord) :=
  bil true V (unit i) - bil false V (unit i) - 4*G i
def moment (i : Coord) :=
  (X-1)*bil true V (unit i) + (X+1)*bil false V (unit i)
    - 8*X*(X*X-1)*K*unit i none - P*Lq i

theorem projection_check (i : Coord) : isZero (delta i) ∧ isZero (moment i) := by
  have E : i = none ∨ i = some 0 ∨ i = some 1 ∨ i = some 2 ∨ i = some 3 ∨
      i = some 4 ∨ i = some 5 ∨ i = some 6 ∨ i = some 7 ∨ i = some 8 := by
    cases i with
    | none => exact Or.inl rfl
    | some j => simp <;> omega
  rcases E with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel

theorem gradient (t : R) (i : Coord) :
    polar true (fun j => ev t (V j)) (unit i) -
      polar false (fun j => ev t (V j)) (unit i) = 4*ev t (G i) := by
  have h := ev_zero t (projection_check i).1
  simp only [delta,ev_sub,ev_bil,ev_mul,ev_num t 4] at h
  grind

theorem weighted (t : R) (hp : ev t P = 0) (i : Coord) :
    (t-1)*polar true (fun j => ev t (V j)) (unit i) +
      (t+1)*polar false (fun j => ev t (V j)) (unit i) =
      8*t*(t*t-1)*ev t K*unit i none := by
  have h := ev_zero t (projection_check i).2
  simp only [moment,ev_sub,ev_add,ev_bil,ev_mul,ev_num t 1,ev_num t 8,ev_X,ev_unit,
    hp,Lean.Grind.Semiring.zero_mul] at h
  grind
end ExactRay
