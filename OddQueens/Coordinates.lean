module

public import OddQueens.Cells

@[expose] public section

/-!
Convert the nine independent integers of Davies III (4.14) into ten
ordered cuts. The reference tube uses integer v close to xi*sqrt n.
No use is made of uniqueness or optimality of the ray.
-/
open FixedBox OddQueens.Model
namespace Ordinary

/-- Raw integer coordinates in order H,A,B,C,M,L,R,i0,j0.
Here i0 and j0 are the signed lattice coefficients of i and j. -/
def decode (n : ℕ) (u : Index → ℤ) : Cuts where
  H := u 0
  A := u 1
  B := u 2
  C := u 3
  S := (7*(n:ℤ)+1)/2 - u 0 - 3*u 1 + 2*u 2 - 3*u 3 - 2*u 5 + 3*u 4 - 2*u 6
  L := u 5
  I := u 0 - u 2 - u 7
  J := u 0 - u 2 + u 8
  K := u 4 + u 7 + u 8
  R := u 6

def offset (n : ℤ) (i : Index) : ℤ :=
  match i.val with
  | 0 => -6*n
  | 1 => -3*n
  | 2 => -6*n
  | 3 => -9*n
  | 4 => -6
  | 5 => 4*n-6
  | 6 => -4*n-6
  | 7 => 6
  | _ => -6

def center (i : Index) : ℤ :=
  match i.val with
  | 0 => -722
  | 1 => 766
  | 2 => 1828
  | 3 => 885
  | 4 => -1623
  | 5 => -1213
  | 6 => -1562
  | 7 => 167
  | _ => 476

def Inside (n : ℕ) (v : ℤ) (u : Index → ℤ) : Prop :=
  ∀ i, |1000*(12*u i + offset n i) - 12*(center i*v)| ≤ 24*v

def zone (n a b x : ℤ) := a*n ≤ 100*x ∧ 100*x ≤ b*n

structure Window (n : ℕ) (z : Cuts) : Prop where
  size : 1000 ≤ n
  acol : zone n 24 26 z.A
  bcol : zone n 49 51 z.B
  ccol : zone n 74 76 z.C
  hrow : zone n 49 51 z.H
  lower : zone n (-35) (-32) z.L
  upper : zone n 32 35 z.R
  sums : zone n 98 102 z.S
  chain : z.S-2*z.B ≤ z.I ∧ z.I ≤ z.H-z.B ∧ z.H-z.B < z.J ∧
    z.J ≤ 2*z.H-z.S ∧ 2*z.H-z.S < z.K ∧ z.K ≤ 0

variable {n : ℕ} {u : Index → ℤ} {v : ℤ} {z : Cuts}

theorem ordered (hz : Window n z) : Ordered n z := by
  obtain ⟨_,a,b,c,h,l,r,s,k⟩ := hz
  unfold zone at a b c h l r s
  constructor <;> omega

theorem affine_lattice (odd : n % 2 = 1) (u : Index → ℤ) :
    let z := decode n u
    z.I-z.J+z.K = u 4 ∧
    2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*u 4+2*z.R) = 7*(n:ℤ)+1 := by
  simp only [decode]
  omega

set_option maxHeartbeats 3000000 in
theorem window (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ))
    (h : Inside n v u) : Window n (decode n u) := by
  have h0 := abs_le.mp (h 0)
  change - (24*v) ≤ 1000*(12*u 0+(-6*(n:ℤ))) - 12*((-722)*v) ∧
      1000*(12*u 0+(-6*(n:ℤ))) - 12*((-722)*v) ≤ 24*v at h0
  have h1 := abs_le.mp (h 1)
  change - (24*v) ≤ 1000*(12*u 1+(-3*(n:ℤ))) - 12*((766)*v) ∧
      1000*(12*u 1+(-3*(n:ℤ))) - 12*((766)*v) ≤ 24*v at h1
  have h2 := abs_le.mp (h 2)
  change - (24*v) ≤ 1000*(12*u 2+(-6*(n:ℤ))) - 12*((1828)*v) ∧
      1000*(12*u 2+(-6*(n:ℤ))) - 12*((1828)*v) ≤ 24*v at h2
  have h3 := abs_le.mp (h 3)
  change - (24*v) ≤ 1000*(12*u 3+(-9*(n:ℤ))) - 12*((885)*v) ∧
      1000*(12*u 3+(-9*(n:ℤ))) - 12*((885)*v) ≤ 24*v at h3
  have h4 := abs_le.mp (h 4)
  change - (24*v) ≤ 1000*(12*u 4+(-6)) - 12*((-1623)*v) ∧
      1000*(12*u 4+(-6)) - 12*((-1623)*v) ≤ 24*v at h4
  have h5 := abs_le.mp (h 5)
  change - (24*v) ≤ 1000*(12*u 5+(4*(n:ℤ)-6)) - 12*((-1213)*v) ∧
      1000*(12*u 5+(4*(n:ℤ)-6)) - 12*((-1213)*v) ≤ 24*v at h5
  have h6 := abs_le.mp (h 6)
  change - (24*v) ≤ 1000*(12*u 6+(-4*(n:ℤ)-6)) - 12*((-1562)*v) ∧
      1000*(12*u 6+(-4*(n:ℤ)-6)) - 12*((-1562)*v) ≤ 24*v at h6
  have h7 := abs_le.mp (h 7)
  change - (24*v) ≤ 1000*(12*u 7+(6)) - 12*((167)*v) ∧
      1000*(12*u 7+(6)) - 12*((167)*v) ≤ 24*v at h7
  have h8 := abs_le.mp (h 8)
  change - (24*v) ≤ 1000*(12*u 8+(-6)) - 12*((476)*v) ∧
      1000*(12*u 8+(-6)) - 12*((476)*v) ≤ 24*v at h8
  constructor <;> (try simp only [zone,decode]) <;> omega

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
def phase (R : Type) [Field R] (n : ℕ) (i : Index) : R := (offset n i:R)/12

def Near (v : ℤ) (goal : Index → R) : Prop :=
  ∀ i, |1000*goal i - ((center i*v:ℤ):R)| ≤ (v:R)

theorem from_radius {goal y : Index → R}
    (large : 1000000 ≤ v) (h : Near v goal)
    (bound : ∀ i, |y i-goal i| ≤ 145)
    (hu : ∀ i, y i = phase R n i + (u i:R)) : Inside n v u := by
  intro i
  have ha := abs_le.mp (h i)
  have he := abs_le.mp (bound i)
  have hv : (1000000:R) ≤ (v:R) := by exact_mod_cast large
  rw [hu i,phase] at he
  have d : |1000*(12*(u i:R)+(offset n i:R)) - 12*((center i*v:ℤ):R)| ≤ 24*(v:R) := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,he.1,he.2,hv]
  exact_mod_cast d
end Ordinary


/-!
The output of rounding is now an ordinary position with computed sizes.
The numerical hypothesis Price makes no reference to queens or maxima.
-/
open FixedBox OddQueens.Model Finset
namespace Ordinary
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {v : ℤ} {goal : Index → R} {x T : R} {g : Dir → R}

def Motion (n : ℕ) (goal : Index → R) (u : Index → ℤ) (e : Dir → R) : Prop :=
  ∀ j, 2*(phase R n j+(u j:R)-goal j) = (comp Numeric.shift j:R)/(Numeric.S:R) +
    ∑ i, e (some i) * (mat i j:R)

theorem rounded (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ))
    (near : Near v goal) (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1) :
    ∃ (u : Index → ℤ) (e : Dir → R), Inside n v u ∧ Window n (decode n u) ∧
      e none = 1 ∧ (∀ i, |e i| ≤ 1) ∧ Motion n goal u e ∧
      ∃ w b : ℕ, Coexist n w b ∧ (w:ℤ) = W n (decode n u) ∧ (b:ℤ) = B n (decode n u) := by
  obtain ⟨y,e,hy,h0,he,hr⟩ := round_box mat (phase R n) goal
    (fun j => (comp Numeric.shift j:R)/(Numeric.S:R)) nearest spans
  choose u hu using hy
  have hin := from_radius large near (radius y goal e he hr) hu
  have hw := window large small hin
  refine ⟨u,e,hin,hw,h0,he,?_,placement (ordered hw)⟩
  intro j
  rw [← hu j]
  exact hr j

def Price (n : ℕ) (v : ℤ) (x T : R) (goal : Index → R) (g : Dir → R) : Prop :=
  ∀ (u : Index → ℤ) (e : Dir → R), Inside n v u → e none = 1 →
    (∀ i, |e i| ≤ 1) → Motion n goal u e →
    1000*(4*T+quad (coeff R true) e) ≤
      4000*(W n (decode n u):R)+172*x*|lin (directional g) e| ∧
    1000*(4*T+quad (coeff R false) e) ≤
      4000*(B n (decode n u):R)+172*x*|lin (directional g) e|

theorem build_of_price (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ))
    (near : Near v goal) (hg : Enclosed g) (price : Price n v x T goal g) :
    Build n x T (concrete (phase R n) goal (directional g) (from_intervals g hg)) := by
  intro y e hy h0 he hr
  change ∀ j, ∃ a : ℤ, y j = phase R n j + (a:R) at hy
  choose u hu using hy
  have hin := from_radius large near (radius y goal e he hr) hu
  obtain ⟨w,b,hc,ew,eb⟩ := placement (ordered (window large small hin))
  have hm : Motion n goal u e := by
    intro j
    rw [← hu j]
    exact hr j
  obtain ⟨fw,fb⟩ := price u e hin h0 he hm
  rw [← ew, Int.cast_natCast] at fw
  rw [← eb, Int.cast_natCast] at fb
  exact ⟨w,b,hc,fw,fb⟩

theorem lower_input (big : 5*10^28 ≤ n) (pos : 0 ≤ x) (sq : x*x = (n:R))
    (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ))
    (near : Near v goal) (hg : Enclosed g)
    (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1)
    (price : Price n v x T goal g) :
    let h : R := 16600 + 31*x/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ x :=
  concrete_threshold big pos sq _ _ _ _ nearest (build_of_price large small near hg price)

end Ordinary

/-!
Polynomial lower expressions in the ten raw cuts. All quarter-squares
are subtracted, so replacing their floors by the full squares is safe.
The identities use the affine lattice equation only.
-/
namespace Ordinary

/-- Twelve times the ten coordinates, including g = 1/2. -/
def scaled (n : ℕ) (z : Cuts) : Numeric.Row :=
  ⟨12*z.H - 6*(n:ℤ), 12*z.A - 3*(n:ℤ), 12*z.B - 6*(n:ℤ),
   12*z.C - 9*(n:ℤ), 12*(z.I-z.J+z.K) - 6,
   12*z.L + 4*(n:ℤ) - 6, 12*z.R - 4*(n:ℤ) - 6,
   12*(z.H-z.B-z.I) + 6, 12*(z.J-z.H+z.B) - 6, 6⟩

/-- Four times the continuous lower expression for white agreements. -/
def lowW (_n : ℕ) (z : Cuts) : ℤ :=
  4*z.A*z.H - 2*(z.H-z.R)*(z.H-z.R+1)
    - 2*(z.A+z.K-1)*(z.A+z.K) + 2*(z.A+z.J-1)*(z.A+z.J)
    - 2*(z.A+z.I-1)*(z.A+z.I)
    + 2*(z.S-z.B)*(z.S-z.B+1) - 2*(z.S-z.C)*(z.S-z.C+1)
    - (z.S-2*z.B-z.L+1)^2

/-- Four times the continuous lower expression for black agreements. -/
def lowB (n : ℕ) (z : Cuts) : ℤ :=
  2*(z.B-z.H+z.K-1)*(z.B-z.H+z.K) - 2*(z.B-z.H+z.J-1)*(z.B-z.H+z.J)
    - (z.S+z.K-2*z.H)^2
    + 2*((n:ℤ)-z.A-z.R)*((n:ℤ)-z.A-z.R+1)
    - 2*((n:ℤ)-z.B-z.R)*((n:ℤ)-z.B-z.R+1) - (z.S-2*z.A-z.R+1)^2
    + 4*((n:ℤ)-z.C)*((n:ℤ)-z.H+z.I-z.J+z.K)
    - 2*((n:ℤ)-z.C)*((n:ℤ)-z.C+1)
    - 2*((n:ℤ)+z.L-z.H-1)*((n:ℤ)+z.L-z.H)

variable {n : ℕ} {z : Cuts}

private lemma scaled_sum (h : 2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) =
    7*(n:ℤ)+1) :
    let x := scaled n z
    x.g-x.h-3*x.a+2*x.b-3*x.c-2*x.l+3*x.m-2*x.r = 12*z.S+6-12*(n:ℤ) := by
  simp only [scaled]
  omega

set_option maxHeartbeats 3000000 in
theorem lowW_eq (h : 2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) =
    7*(n:ℤ)+1) :
    144 * lowW n z = 84 * (n:ℤ)^2 + 24 * (n:ℤ) + Numeric.four true (scaled n z) + 144 := by
  apply sub_eq_zero.mp
  calc
    _ = 24 * (n:ℤ) * (2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) -
        (7*(n:ℤ)+1)) := by
      simp only [Numeric.four, scaled_sum h, ↓reduceIte]
      simp only [scaled, lowW]
      ring
    _ = 0 := by rw [h, sub_self, mul_zero]

set_option maxHeartbeats 3000000 in
theorem lowB_eq (h : 2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) =
    7*(n:ℤ)+1) :
    144 * lowB n z = 84 * (n:ℤ)^2 - 24 * (n:ℤ) + Numeric.four false (scaled n z) + 72 := by
  apply sub_eq_zero.mp
  calc
    _ = -24 * (n:ℤ) * (2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) -
        (7*(n:ℤ)+1)) := by
      simp only [Numeric.four, scaled_sum h, Bool.false_eq_true, ↓reduceIte]
      simp only [scaled, lowB]
      ring
    _ = 0 := by rw [h, sub_self, mul_zero]
end Ordinary
