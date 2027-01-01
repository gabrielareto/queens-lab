module

public import OddQueens.Quadratic
public import OddQueens.Intervals

@[expose] public section

/-!
Scalar interval endpoints suffice. The slope and the zero coordinate
are conclusions, rather than extra cost assumptions.
-/
open FixedBox OddQueens.Model
namespace RayProof
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {r g : Vec R} {t τ T κ x : R} {q : Bool → R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem RootData.zero (data : RootData n t τ T κ q r g) : r none = 0 := by
  have v := congrFun data.axis none
  change ExactRay.Jet.ev t (ExactRay.V none) = ExactRay.Jet.ev t ExactRay.D * r none at v
  apply mul_left_cancel₀ data.nz
  rw [← v,mul_zero]
  exact ExactRay.Jet.ev_zero t (by decide +kernel)

theorem RootData.slope (data : RootData n t τ T κ q r g)
    (ht : 20 ≤ 3*t) (pos : 0 ≤ x) (lo : x ≤ 10*τ) (hi : 1000*τ ≤ 149*x) :
    SmallSlope τ x q := by
  have p : 0 < t := by linarith only [ht]
  have z : 0 ≤ τ := by linarith only [pos,lo]
  intro w
  have h : |200*q w| ≤ 115 := by
    apply (mul_le_mul_iff_right₀ p).mp
    rw [← abs_of_pos p] -- replace the positive factor on both sides
    rw [← abs_mul,abs_of_pos p,abs_le]
    cases w <;> constructor <;> linarith only [ht,data.white,data.black]
  have a := mul_le_mul_of_nonneg_left h z
  rw [show 2000*τ*q w = 10*τ*(200*q w) by ring,abs_mul,abs_of_nonneg (by
    linarith only [z] : 0 ≤ 10*τ)]
  linarith only [a,hi,pos]

theorem lower_of_root (odd : n % 2 = 1) (big : 5*10^28 ≤ n)
    (pos : 0 ≤ x) (sq : x*x = (n:R)) (lo : x ≤ 10*τ) (hi : 1000*τ ≤ 149*x)
    (ray : Ordinary.AxisBounds (fun j => r (some j))) (hg : Enclosed g)
    (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1)
    (data : RootData n t τ T κ q r g) (ht : 20 ≤ 3*t) :
    let h : R := 16600 + 31*x/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ x :=
  lower_of_ray odd big pos sq lo (by linarith only [hi,pos]) ray hg nearest
    data.constants data.derivatives (data.slope ht pos lo hi) data.zero

end RayProof

/-!
Real-analysis interface. The field only has to support the standard
intermediate value principle for this polynomial, nonnegative square
roots, and rounding to nearest integers. No prescribed real numbers
or numerical accuracy hypotheses are required of the caller.
-/
open FixedBox OddQueens.Model ExactRay ExactRay.Jet
namespace RayProof
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {t τ x : R}

def axisAt (t : R) : Vec R := fun i => ev t (V i)/ev t D
def gradAt (t : R) : Vec R := fun i => ev t (G i)/ev t D
def lossAt (t : R) := (-(t*t-1)*ev t K)/(2*ev t D)
def priceAt (t : R) (w : Bool) := (if w then t+1 else 1-t)/(2*t)
def target (n : ℕ) (t τ : R) := (84*(n:R)^2+(-24*(n:R))/t)/576 - lossAt t*τ

theorem data_at (ht : Tube.Inside t) (root : ev t P = 0)
    (scale : 12*t^2*ev t E*τ^2 = ev t D*(n:R)) :
    RootData n t τ (target n t τ) (lossAt t) (priceAt t) (axisAt t) (gradAt t) := by
  have hd := (Tube.pos ht _ Tube.denom).ne'
  have tp : 0 < t := by linarith only [ht.large]
  have z : (2:R) ≠ 0 := by exact_mod_cast (show (2:ℕ) ≠ 0 by decide)
  refine ⟨root,tp.ne',hd,?_,?_,scale,?_,?_,?_,?_⟩
  · funext i
    exact (mul_div_cancel₀ _ hd).symm
  · intro i
    exact (mul_div_cancel₀ _ hd).symm
  · have u : (576:R) ≠ 0 := by exact_mod_cast (show (576:ℕ) ≠ 0 by decide)
    rw [target,sub_add_cancel,mul_div_cancel₀ _ u,add_sub_cancel_left,mul_div_cancel₀ _ tp.ne']
  · exact mul_div_cancel₀ _ (mul_ne_zero z hd)
  · exact mul_div_cancel₀ _ (mul_ne_zero z tp.ne')
  · exact mul_div_cancel₀ _ (mul_ne_zero z tp.ne')

theorem near_axis (ht : Tube.Inside t) : Ordinary.AxisBounds (fun j => axisAt t (some j)) := by
  intro j
  have nz := (Tube.pos ht _ Tube.denom).ne'
  have h := Tube.ratio ht (Tube.axes j) (r := axisAt t (some j)) (mul_div_cancel₀ _ nz).symm
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat] at h
  rw [show 2*(1000*axisAt t (some j) - (Ordinary.center j:R)) =
    2000*axisAt t (some j)-2*(Ordinary.center j:R) by ring]
  exact h

theorem near_gradient (ht : Tube.Inside t) : Enclosed (gradAt t) := by
  intro i
  have nz := (Tube.pos ht _ Tube.denom).ne'
  have h := Tube.ratio ht (Tube.slopes i) (r := gradAt t i) (mul_div_cancel₀ _ nz).symm
  rw [Int.cast_pow,Int.cast_ofNat] at h
  exact h

def Sqrts (R : Type) [Field R] [LinearOrder R] : Prop :=
  ∀ c : R, 0 ≤ c → ∃ y : R, 0 ≤ y ∧ y*y=c
def Nearest (R : Type) [Field R] [LinearOrder R] : Prop :=
  ∀ y : R, ∃ z : ℤ, |2*((z:R)-y)| ≤ 1

structure Parameters (n : ℕ) (t x τ : R) : Prop where
  inside : Tube.Inside t
  root : ev t P = 0
  pos : 0 ≤ x
  sq : x*x = (n:R)
  tau : 0 ≤ τ
  scale : 12*t^2*ev t E*τ^2 = ev t D*(n:R)

theorem parameters (n : ℕ) (iv : Tube.IVT R) (roots : Sqrts R) :
    ∃ t x τ : R, Parameters n t x τ := by
  obtain ⟨t,ht,pt⟩ := Tube.has_root iv
  have hn : (0:R) ≤ (n:R) := by exact_mod_cast Nat.zero_le n
  obtain ⟨x,hx,sx⟩ := roots _ hn
  have hd := Tube.pos ht _ Tube.denom
  have z := Tube.pos ht _ Tube.rate_bounds.1
  obtain ⟨τ,hτ,sτ⟩ := roots _ (div_nonneg (mul_nonneg hd.le hn) z.le)
  refine ⟨t,x,τ,ht,pt,hx,sx,hτ,?_⟩
  have k := mul_div_cancel₀ (ev t D*(n:R)) z.ne'
  rw [← sτ,Tube.rate,ev_mul,ev_mul,ev_mul,ev_X,ev_num] at k
  rw [pow_two t,pow_two τ]
  exact k

def Entry (n : ℕ) (t x τ : R) : Prop :=
  let h : R := 16600 + 31*x/10^12
  0 ≤ h ∧ target n t τ ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ x

theorem entry (odd : n % 2 = 1) (big : 5*10^28 ≤ n) (p : Parameters n t x τ)
    (rounding : Nearest R) : Entry n t x τ := by
  obtain ⟨lo,hi⟩ := Tube.inside_scale p.inside p.pos p.tau (by rw [p.sq];exact p.scale)
  exact lower_of_root odd big p.pos p.sq lo hi (near_axis p.inside) (near_gradient p.inside)
    rounding (data_at p.inside p.root p.scale) p.inside.large

theorem existence (odd : n % 2 = 1) (big : 5*10^28 ≤ n) (iv : Tube.IVT R)
    (roots : Sqrts R) (rounding : Nearest R) :
    ∃ t x τ : R, Parameters n t x τ ∧ Entry n t x τ := by
  obtain ⟨t,x,τ,p⟩ := parameters n iv roots
  exact ⟨t,x,τ,p,entry odd big p rounding⟩

end RayProof
