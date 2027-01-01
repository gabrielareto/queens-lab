module

public import OddQueens.Board

@[expose] public section

/-!
Integer checks of the fixed matrix. All reductions use the kernel.
Rows 1 through 9 are integral directions. The last row is a rational
translation scaled by S, with last entry S.
G is a centre for an external interval, in units of 10^(-18).
-/
namespace Numeric
structure Row where
  h : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  m : ℤ
  l : ℤ
  r : ℤ
  i : ℤ
  j : ℤ
  g : ℤ
def base : List Row := [
  ⟨-6, 32, 22, -27, -69, -78, 8, -10, 80, 0⟩,
  ⟨-21, 40, 27, -22, -27, -49, 14, 6, 29, 0⟩,
  ⟨8, 10, -43, -22, 87, 49, 46, 26, 32, 0⟩,
  ⟨-13, 45, 21, 58, 13, -44, -46, -18, -31, 0⟩,
  ⟨-64, 32, 52, 7, -76, -65, -41, -10, -48, 0⟩,
  ⟨42, 0, 39, 0, 5, -3, 23, 24, -37, 0⟩,
  ⟨-1, 0, 1, 0, 0, 1, 1, -2, 1, 0⟩,
  ⟨0, -1, -1, 0, 0, 0, 1, 1, 0, 0⟩,
  ⟨0, 0, 1, 1, 0, -1, 0, -1, 1, 0⟩]
def inv : List Row := [
  ⟨-1011276457, 1857652361, -995941435, -15492593, -915130908, -464620448, -1654849315, 2004477725, -1042337217, 0⟩,
  ⟨1585018367, -2911580796, 1560983108, 24282227, 1434325191, 728220200, 2593718603, -3141706690, 1633701270, 0⟩,
  ⟨2375993758, -4364553712, 2339964128, 36399843, 2150099817, 1091625615, 3888068011, -4709519865, 2448971005, 0⟩,
  ⟨4276343300, -7855378391, 4211496721, 65512893, 3869776558, 1964721443, 6997793464, -8476252789, 4407688661, 0⟩,
  ⟨-2617987545, 4809081345, -2578288315, -40107149, -2369086418, -1202807143, -4284065812, 5189182129, -2698397487, 0⟩,
  ⟨4760696613, -8745105497, 4688505288, 72933108, 4308080727, 2187252534, 7790387559, -9436302260, 4906918600, 0⟩,
  ⟨-1147657129, 2108175228, -1130254027, -17581923, -1038545398, -527279129, -1878022177, 2274801451, -1182906741, 0⟩,
  ⟨5108669254, -9384309736, 5031201263, 78263993, 4622970406, 2347124944, 8359808791, -10126028005, 5265579016, 0⟩,
  ⟨3217028809, -5909483130, 3168245702, 49284365, 2911174758, 1478030420, 5264334875, -6376557611, 3315837951, 0⟩]
def cols : List Row := [
  ⟨-6, -21, 8, -13, -64, 42, -1, 0, 0, 0⟩,
  ⟨32, 40, 10, 45, 32, 0, 0, -1, 0, 0⟩,
  ⟨22, 27, -43, 21, 52, 39, 1, -1, 1, 0⟩,
  ⟨-27, -22, -22, 58, 7, 0, 0, 0, 1, 0⟩,
  ⟨-69, -27, 87, 13, -76, 5, 0, 0, 0, 0⟩,
  ⟨-78, -49, 49, -44, -65, -3, 1, 0, -1, 0⟩,
  ⟨8, 14, 46, -46, -41, 23, 1, 1, 0, 0⟩,
  ⟨-10, 6, 26, -18, -10, 24, -2, 1, -1, 0⟩,
  ⟨80, 29, 32, -31, -48, -37, 1, 0, 1, 0⟩]
def unit : List Row := [
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩]
def G : Row := ⟨597957874383974648, -937205852085333925, -1404901861643027645, -2528559952204870273, 1547990420140901345, -2814953327117677385, 678598431343048788, -3020706145071410358, -1902197658341189826, 577627634048367366⟩
def S : ℤ := 100000000000000
def shift : Row := ⟨0, 61632952116455, 0, 0, 0, 0, 0, 0, 0, 100000000000000⟩
def add (x y : Row) : Row := ⟨x.h + y.h, x.a + y.a, x.b + y.b, x.c + y.c, x.m + y.m, x.l + y.l, x.r + y.r, x.i + y.i, x.j + y.j, x.g + y.g⟩
def scale (x : Row) : Row := ⟨S * x.h, S * x.a, S * x.b, S * x.c, S * x.m, S * x.l, S * x.r, S * x.i, S * x.j, S * x.g⟩
def dot (x y : Row) : ℤ :=
  x.h * y.h + x.a * y.a + x.b * y.b + x.c * y.c + x.m * y.m + x.l * y.l + x.r * y.r + x.i * y.i + x.j * y.j + x.g * y.g
def size (x : Row) : ℤ :=
  |x.h| + |x.a| + |x.b| + |x.c| + |x.m| + |x.l| + |x.r| + |x.i| + |x.j| + |x.g|

def rows := base.map scale ++ [shift]
def checkInverse : Bool :=
  (inv.map (fun v => cols.map (dot v))) == (unit.map (fun v => unit.map (dot v)))

def error : ℤ := (rows.map (fun v => |dot G v| + size v)).sum

def rad : ℤ := (unit.map (fun u =>
  (rows.map (fun v => |dot u v|)).sum)).foldl max 0

def four (white : Bool) (x : Row) : ℤ :=
  let s := x.g-x.h-3*x.a+2*x.b-3*x.c-2*x.l+3*x.m-2*x.r
  let u := x.b-x.h
  let e := x.h+x.b-s
  let k := x.m+u+x.i+x.j
  let z := -2*(x.h^2+x.a^2+x.b^2+x.c^2)-s^2
  if white then
    z-x.l^2-2*x.r^2+4*(x.h*x.a+x.c*s-x.a*x.m+x.h*x.r-x.b*x.l)+2*s*x.l+
      2*(-(u+x.i)^2+(u-x.j)^2-(u-k)^2)
  else
    z-2*x.l^2-x.r^2+4*(x.h*x.c+x.a*s-x.c*x.m+x.h*x.l-x.b*x.r)+2*s*x.r+
      2*(k^2-x.j^2)-(k-e)^2

def cost (w : Bool) : ℤ :=
  (rows.map (fun v => (rows.map (fun t =>
    |four w (add v t) - four w v - four w t|)).sum - 2*max 0 (four w v))).sum

set_option maxRecDepth 8000 in
theorem inverse_ok : checkInverse = true := by decide +kernel
set_option maxRecDepth 8000 in
theorem gamma_ok : 10^12 * error ≤ 700 * 10^18 * S := by decide +kernel
set_option maxRecDepth 8000 in
theorem radius_ok : rad ≤ 290*S := by decide +kernel
set_option maxRecDepth 8000 in
theorem white_ok : cost true ≤ 66400 * 8 * S^2 := by decide +kernel
set_option maxRecDepth 8000 in
theorem black_ok : cost false ≤ 66400 * 8 * S^2 := by decide +kernel
end Numeric
