module

public import Init

@[expose] public section

/-!
Univariate integer-polynomial certificates for Davies's odd ray.
No tactics beyond Init. Coefficients are stored in ascending powers.
The evaluation lemmas transport the coefficient checks to any commutative
ring, including ordered fields carrying the standard Lean.Grind instance.
-/
namespace ExactRay
structure Jet where
  val : List Int

namespace Jet
attribute [local instance] Lean.Grind.Ring.intCast
def add : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::u, k::v => (h+k)::add u v

def mul : List Int → List Int → List Int
  | [], _ => []
  | h::u, v => add (v.map (fun k => h*k)) (0::mul u v)

instance : Add Jet := ⟨fun a b => ⟨add a.val b.val⟩⟩
instance : Mul Jet := ⟨fun a b => ⟨mul a.val b.val⟩⟩
instance : Neg Jet := ⟨fun a => ⟨a.val.map (fun x => -x)⟩⟩
instance : Sub Jet := ⟨fun a b => a + -b⟩
instance (n : Nat) : OfNat Jet n := ⟨⟨[Int.ofNat n]⟩⟩
instance : HPow Jet Nat Jet := ⟨fun a n => Nat.rec 1 (fun _ x => x*a) n⟩

variable {R : Type} [Lean.Grind.CommRing R]
def eval (t : R) : List Int → R
  | [] => 0
  | h::u => Int.cast h + t*eval t u
def ev (t : R) (a : Jet) := eval t a.val
def isZero (a : Jet) : Prop := a.val.all (fun x => x == 0) = true
instance (a : Jet) : Decidable a.isZero := by unfold isZero; infer_instance

theorem eval_add (t : R) (a b : List Int) : eval t (add a b) = eval t a + eval t b := by
  induction a generalizing b with
  | nil => simp only [add,eval]; grind
  | cons h u ih =>
    cases b with
    | nil => simp only [add,eval]; grind
    | cons k v => simp only [add,eval,ih,Lean.Grind.Ring.intCast_add]; grind

theorem eval_scale (t : R) (h : Int) (b : List Int) :
    eval t (b.map (fun k => h*k)) = Int.cast h * eval t b := by
  induction b with
  | nil => simp only [List.map_nil,eval]; grind
  | cons k v ih => simp only [List.map_cons,eval,ih,Lean.Grind.Ring.intCast_mul]; grind

theorem eval_mul (t : R) (a b : List Int) : eval t (mul a b) = eval t a * eval t b := by
  induction a with
  | nil => simp only [mul,eval]; grind
  | cons h u ih =>
    simp only [mul,eval,eval_add,eval_scale,ih,Lean.Grind.Ring.intCast_zero]; grind

theorem eval_neg (t : R) (a : List Int) :
    eval t (a.map (fun x => -x)) = -eval t a := by
  induction a with
  | nil => simp only [List.map_nil,eval]; grind
  | cons k v ih => simp only [List.map_cons,eval,ih,Lean.Grind.Ring.intCast_neg]; grind

theorem ev_add (t : R) (a b : Jet) : ev t (a+b) = ev t a + ev t b := eval_add t a.val b.val
theorem ev_neg (t : R) (a : Jet) : ev t (-a) = -ev t a := eval_neg t a.val
theorem ev_mul (t : R) (a b : Jet) : ev t (a*b) = ev t a * ev t b := eval_mul t a.val b.val
theorem ev_sub (t : R) (a b : Jet) : ev t (a-b) = ev t a - ev t b := by
  change ev t (a + -b) = _
  rw [ev_add,ev_neg,Lean.Grind.Ring.sub_eq_add_neg]
theorem ev_num (t : R) (n : Nat) : ev t (OfNat.ofNat n) = (OfNat.ofNat n : R) := by
  change eval t [Int.ofNat n] = _
  simp only [eval]
  have e : (Int.cast (Int.ofNat n):R) = OfNat.ofNat n := Lean.Grind.Ring.intCast_ofNat n
  rw [e]
  grind
theorem ev_sq (t : R) (a : Jet) : ev t (a^2) = (ev t a)^2 := by
  change ev t ((1*a)*a) = _
  rw [ev_mul,ev_mul,ev_num]
  grind
theorem ev_zero (t : R) {a : Jet} (h : isZero a) : ev t a = 0 := by
  cases a with
  | mk v =>
    change v.all (fun x => x == 0) = true at h
    change eval t v = 0
    induction v with
    | nil => rw [eval]
    | cons x v ih =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      rw [eval,h.1,ih h.2,Lean.Grind.Ring.intCast_zero]
      grind
end Jet
end ExactRay
namespace ExactRay
open Jet
abbrev Coord := Option (Fin 9)

section Forms
variable {A : Type} [Add A] [Sub A] [Neg A] [Mul A] [HPow A Nat A]
  [OfNat A 2] [OfNat A 3] [OfNat A 4]
def f (white : Bool) (x : Coord → A) : A :=
  let h := x (some 0)
  let a := x (some 1)
  let b := x (some 2)
  let c := x (some 3)
  let m := x (some 4)
  let l := x (some 5)
  let r := x (some 6)
  let i := x (some 7)
  let j := x (some 8)
  let s := x none-h-3*a+2*b-3*c-2*l+3*m-2*r
  let u := b-h
  let e := h+b-s
  let k := m+u+i+j
  let z := -2*(h^2+a^2+b^2+c^2)-s^2
  if white then
    z-l^2-2*r^2+4*(h*a+c*s-a*m+h*r-b*l)+2*s*l+
      2*(-(u+i)^2+(u-j)^2-(u-k)^2)
  else
    z-2*l^2-r^2+4*(h*c+a*s-c*m+h*l-b*r)+2*s*r+
      2*(k^2-j^2)-(k-e)^2

def polar (b : Bool) (z v : Coord → A) :=
  f b (fun j => z j + v j) - f b z - f b v
end Forms

def unit {A : Type} [OfNat A 0] [OfNat A 1] (i j : Coord) : A :=
  if i=j then 1 else 0

variable {R : Type} [Lean.Grind.CommRing R]
theorem ev_form (t : R) (c : Bool) (x : Coord → Jet) :
    ev t (f c x) = f c (fun j => ev t (x j)) := by
  cases c <;> simp only [f,Bool.false_eq_true,ite_false,ite_true,
    ev_add,ev_mul,ev_sq,ev_num t 2,ev_num t 3,ev_num t 4,ev_neg,ev_sub]
theorem ev_unit (t : R) (i j : Coord) : ev t (unit i j) = unit i j := by
  unfold unit
  split <;> rw [ev_num]
theorem ev_polar (t : R) (c : Bool) (x : Coord → Jet) (i : Coord) :
    ev t (polar c x (unit i)) = polar c (fun j => ev t (x j)) (unit i) := by
  simp only [polar,ev_sub,ev_form,ev_add,ev_unit]

-- Coefficients in order of increasing powers.
def X : Jet := ⟨[0, 1]⟩
def P : Jet := ⟨[-27, -1698, 3703, 556, -1101, 134, 1]⟩
def D : Jet := ⟨[-3, -186, 1345, 2312, -2357, 450, 7]⟩
def E : Jet := ⟨[-1698, 7406, 1668, -4404, 670, 6]⟩
def K : Jet := ⟨[-1, -26, 120, -46, 1]⟩
def Wq : Jet := ⟨[6, 0, 2318, 14628, -270, -15256, 4570, 84]⟩
def Bq : Jet := ⟨[6, 0, 3062, 3868, -28014, 22456, -4430, -84]⟩
def V (j : Coord) : Jet := match j with
  | none => ⟨[0]⟩
  | some i => match i.val with
    | 0 => ⟨[3, 150, 1169, 788, -395, -154, 7]⟩
    | 1 => ⟨[0, 45, -1645, 910, -702, 277, -5]⟩
    | 2 => ⟨[-3, -204, -671, 580, -1445, 632, -9]⟩
    | 3 => ⟨[0, 63, 695, -578, -466, 291, -5]⟩
    | 4 => ⟨[0, 18, 1998, -608, 576, -418, 2]⟩
    | 5 => ⟨[-3, -224, 3147, -1960, 995, -392, 5]⟩
    | 6 => ⟨[-3, -256, 443, 1208, 115, -392, 5]⟩
    | 7 => ⟨[6, 342, -464, -384, 10, 42]⟩
    | _ => ⟨[-3, -168, 403, -40, -197, -16, 21]⟩
def G (j : Coord) : Jet := match j with
  | none => ⟨[0, 46, 3068, -4848, 1524, -14]⟩
  | some i => match i.val with
    | 0 => ⟨[0, -108, -6828, 11392, -5184, 476, 28]⟩
    | 1 => ⟨[0, -138, -9186, 16884, -6060, 278, 14]⟩
    | 2 => ⟨[0, 48, 3396, -4864, 3016, -448, -28]⟩
    | 3 => ⟨[0, -138, -9222, 12204, -3084, -194, -14]⟩
    | 4 => ⟨[0, 138, 8886, -15536, 5928, -58, -30]⟩
    | 5 => ⟨[0, -84, -5484, 6876, -452, -632]⟩
    | 6 => ⟨[0, -84, -5436, 10932, -5204, 688]⟩
    | 7 => ⟨[0, -6, -354, 1088, 2160, -858, -14]⟩
    | _ => ⟨[0, 0, -12, 624, 1776, -848, 28]⟩
def Lq (j : Coord) : Jet := match j with
  | none => ⟨[0, 8]⟩
  | some i => match i.val with
    | 0 => ⟨[0, -16]⟩
    | 1 => ⟨[0, -24]⟩
    | 2 => ⟨[0, 8]⟩
    | 3 => ⟨[0, -24]⟩
    | 4 => ⟨[0, 24]⟩
    | 5 => ⟨[0, -16]⟩
    | 6 => ⟨[0, -16]⟩
    | 7 => ⟨[0]⟩
    | _ => ⟨[0]⟩
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
theorem ev_X (t : R) : ev t X = t := by
  simp only [ev,X,eval,Lean.Grind.Ring.intCast_zero]
  grind

theorem white_cert :
    isZero (f true V + 2*(X*X+X)*D*E-P*Wq) := by decide +kernel
theorem black_cert :
    isZero (f false V + 2*(-X*X+X)*D*E-P*Bq) := by decide +kernel

theorem white_ray (t : R) (hp : ev t P = 0) :
    f true (fun j => ev t (V j)) + 2*(t*t+t)*ev t D*ev t E = 0 := by
  have h := ev_zero t white_cert
  rw [ev_sub,ev_add,ev_form,ev_mul,ev_mul,ev_mul,ev_num,ev_add,ev_mul,
    ev_X,ev_mul,hp,Lean.Grind.Semiring.zero_mul,Lean.Grind.Ring.sub_eq_add_neg] at h
  grind

theorem black_ray (t : R) (hp : ev t P = 0) :
    f false (fun j => ev t (V j)) + 2*(-t*t+t)*ev t D*ev t E = 0 := by
  have h := ev_zero t black_cert
  rw [ev_sub,ev_add,ev_form,ev_mul,ev_mul,ev_mul,ev_num,ev_add,ev_mul,
    ev_neg,ev_X,ev_mul,hp,Lean.Grind.Semiring.zero_mul,Lean.Grind.Ring.sub_eq_add_neg] at h
  grind
end ExactRay
