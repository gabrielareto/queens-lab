module

public import OddQueens.Coordinates

@[expose] public section

/-!
Four elementary evaluations for a rectangle with one or two diagonals.
Reflecting x=f-1-u converts a difference restriction to a triangle.
-/
open Finset
namespace Ordinary
def Tn (t : ℤ) := (Slice.tri t.toNat : ℤ)
def Fn (t : ℤ) := (Slice.stripe t.toNat : ℤ)
variable {n : ℕ} {a f b c s d t : ℤ}

lemma tri_zero (h : t ≤ 0) : Tn t = 0 := by
  rw [Tn, show t.toNat = 0 by omega]
  rfl
lemma tri_eval (h : 0 ≤ t) : 2*Tn t = t*(t+1) := by
  have e : 2*Tn t = (t.toNat:ℤ)*((t.toNat:ℤ)+1) := by
    unfold Tn
    exact_mod_cast Slice.triangular t.toNat
  rwa [Int.toNat_of_nonneg h] at e
lemma stripe_eval (h : 0 ≤ t) : 4*Fn t ≤ (t+1)^2 := by
  have he := Slice.correction t.toNat
  have e : 4*Fn t ≤ ((t.toNat:ℤ)+1)*((t.toNat:ℤ)+1) := by
    unfold Fn
    exact_mod_cast (show 4*Slice.stripe t.toNat ≤ (t.toNat+1)*(t.toNat+1) by omega)
  rwa [Int.toNat_of_nonneg h,← pow_two] at e

lemma corner_zero (h : s ≤ a+b) (d : ℤ) : corner a b s d = 0 := by
  rw [corner,show (s-a-b).toNat = 0 by omega]
  rfl

lemma corner_tri (h : 0 ≤ d+a-b) (k : s ≤ 2*a+d) :
    corner a b s d = Tn (s-a-b) := by
  have e := Slice.positive (s-a-b).toNat _ h
  rw [show (((s-a-b).toNat:ℤ)-(d+a-b)).toNat = 0 by omega, Slice.stripe, Nat.add_zero] at e
  exact congrArg Nat.cast e

lemma corner_pos (h : 0 ≤ d+a-b) (k : a+b ≤ s) :
    corner a b s d = Tn (s-a-b) - Fn (s-2*a-d) := by
  have e := Slice.positive (s-a-b).toNat _ h
  rw [show (((s-a-b).toNat:ℤ)-(d+a-b)).toNat = (s-2*a-d).toNat by omega] at e
  unfold corner Tn Fn
  apply eq_sub_of_add_eq
  exact_mod_cast e

lemma corner_neg (h : d+a-b < 0) :
    corner a b s d = Fn (s+d-2*b-1) := by
  have e := Slice.negative (s-a-b).toNat _ h
  rw [show (((s-a-b).toNat:ℤ)+(d+a-b)-1).toNat = (s+d-2*b-1).toNat by omega] at e
  exact congrArg Nat.cast e

lemma corner_empty (h : d+a-b < 0) (k : s+d ≤ 2*b+1) :
    corner a b s d = 0 := by
  rw [corner_neg h,Fn,show (s+d-2*b-1).toNat = 0 by omega]
  rfl

def area (a f b c s d : ℤ) :=
  corner a b s d - corner a c s d - (corner f b s d - corner f c s d)
def allD (a f b c d : ℤ) :=
  Tn (f-b+d-1) - Tn (f-c+d-1) - (Tn (a-b+d-1) - Tn (a-c+d-1))

lemma area_mass (hx : 0 ≤ a ∧ a ≤ f) (hy : 0 ≤ b ∧ b ≤ c) (hs : s ≤ 2*(n:ℤ)) (d : ℤ) :
    mass n (fun p => band a f (X p) ∧ band b c (Y p) ∧ Z p < s ∧ D p < d) =
      area a f b c s d := by
  have e (x : ℤ) (h : 0 ≤ x) :
      mass n (fun p => x ≤ X p ∧ band b c (Y p) ∧ Z p < s ∧ D p < d) =
      corner x b s d - corner x c s d := by
    rw [← mass_corner h hy.1 hs, ← mass_corner h (by omega : 0 ≤ c) hs]
    apply cut <;> unfold band <;> intros <;> omega
  rw [area,← e a hx.1,← e f (by omega)]
  apply cut <;> unfold band <;> intros <;> omega

lemma area_full (hx : 0 ≤ a ∧ a ≤ f ∧ f ≤ n) (hy : 0 ≤ b ∧ b ≤ c ∧ c ≤ n)
    (hs : f+c ≤ s) (ht : s ≤ 2*(n:ℤ)) (hd : d ≤ n) :
    area a f b c s d = allD a f b c d := by
  let t := f-b+d-1
  have ht' : t ≤ 2*(n:ℤ) := by dsimp [t]; omega
  have reflx : area a f b c s d = area 0 (f-a) 0 (c-b) t (2*(n:ℤ)) := by
    rw [← area_mass ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ ht,
        ← area_mass ⟨le_rfl,by omega⟩ ⟨le_rfl,by omega⟩ ht']
    unfold mass
    congr 1
    apply card_bij (fun p _ => ((f-1-X p).toNat,(Y p-b).toNat))
    · intro p hp
      rw [in_points] at hp ⊢
      simp only [band,t,X,Y,Z,D] at hp ⊢
      omega
    · intro p hp q hq h
      rw [in_points] at hp hq
      simp only [band,X,Y,Prod.mk.injEq] at hp hq h
      apply Prod.ext <;> omega
    · intro p hp
      rw [in_points] at hp
      refine ⟨((f-1-X p).toNat,(Y p+b).toNat),?_,?_⟩
      · rw [in_points]
        simp only [band,t,X,Y,Z,D] at hp ⊢
        omega
      · simp only [band,t,X,Y,Z,D] at hp ⊢
        apply Prod.ext <;> omega
  rw [reflx,area]
  simp only [t,allD]
  rw [corner_tri (by omega) (by omega),corner_tri (by omega) (by omega),
      corner_tri (by omega) (by omega),corner_tri (by omega) (by omega)]
  congr 2 <;> congr 1 <;> omega

lemma area_one (h : s ≤ f+b) (k : s ≤ a+c) (l : b ≤ c) :
    area a f b c s d = corner a b s d := by
  rw [area,corner_zero k,corner_zero h,corner_zero (by omega : s ≤ f+c)]
  omega
end Ordinary

/-!
The four column bands as doubled triangular polynomials and the three
remaining quarter-squares. W and B are counts for the same two armies.
-/
namespace Ordinary
variable {n : ℕ} {a f b c s d t : ℤ} {z : Cuts}

def alt (q : ℤ → ℤ) (l r i j k m : ℤ) := q r - q l + (q j - q i + (q m - q k))
lemma line_alt (a f b c s t l r i j k m : ℤ) :
    lineTotal a f b c s t l r i j k m =
    alt (area a f b c t) l r i j k m - alt (area a f b c s) l r i j k m := by
  have E (u v : ℤ) : rect a f b c t u v = area a f b c t v - area a f b c t u := by
    unfold rect vert diff area
    omega
  have F (u v : ℤ) : rect a f b c s u v = area a f b c s v - area a f b c s u := by
    unfold rect vert diff area
    omega
  simp only [lineTotal,block,E,F,alt]
  omega

lemma area_zero (hx : a ≤ f) (hy : b ≤ c) (hs : s ≤ a+b) (d : ℤ) : area a f b c s d = 0 := by
  rw [area_one (by omega) (by omega) hy,corner_zero hs]

lemma alt_full (hx : 0 ≤ a ∧ a ≤ f ∧ f ≤ n) (hy : 0 ≤ b ∧ b ≤ c ∧ c ≤ n)
    (hs : f+c ≤ s) (ht : s ≤ 2*(n:ℤ)) {l r i j k m : ℤ}
    (hd : l ≤ r ∧ r ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧ m ≤ n) :
    alt (area a f b c s) l r i j k m = alt (allD a f b c) l r i j k m := by
  unfold alt
  repeat rw [area_full hx hy hs ht (by omega)]

lemma zeroD (hx : a ≤ f) (hy : b ≤ c) (hd : f+d ≤ b) : allD a f b c d = 0 := by
  unfold allD
  repeat rw [tri_zero (by omega)]
  rfl
lemma singleD (hx : a ≤ f) (_hy : b ≤ c) (h : a+d ≤ b) (k : f+d ≤ c) :
    allD a f b c d = Tn (f-b+d-1) := by
  rw [allD,tri_zero (by omega : f-c+d-1 ≤ 0),tri_zero (by omega : a-b+d-1 ≤ 0),
    tri_zero (by omega : a-c+d-1 ≤ 0)]
  omega
lemma doubleD (hx : a ≤ f) (h : f+d ≤ c) :
    allD a f b c d = Tn (f-b+d-1) - Tn (a-b+d-1) := by
  rw [allD,tri_zero (by omega : f-c+d-1 ≤ 0),tri_zero (by omega : a-c+d-1 ≤ 0)]
  omega
lemma fullD (hx : a ≤ f) (hy : b ≤ c) (h : c ≤ a+d) :
    2*allD a f b c d = 2*(f-a)*(c-b) := by
  have ev {x : ℤ} (e : -1 ≤ x) : 2*Tn x = x*(x+1) := by
    by_cases q : x = -1
    · rw [q,tri_zero (by omega)]
      decide
    · exact tri_eval (by omega)
  simp only [allD,mul_sub]
  repeat rw [ev (by omega)]
  ring

lemma wleft (hw : Window n z) :
    2*lineTotal 0 z.A 0 z.H 0 z.S (-(n:ℤ)) z.L z.I z.J z.K z.R =
      2*z.A*z.H - (z.H-z.R)*(z.H-z.R+1)
      - (z.A+z.K-1)*(z.A+z.K) + (z.A+z.J-1)*(z.A+z.J)
      - (z.A+z.I-1)*(z.A+z.I) := by
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  rw [line_alt,alt_full (n:=n) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have E (d : ℤ) : area 0 z.A 0 z.H 0 d = 0 := area_zero (by omega) (by omega) (by omega) d
  have G (d : ℤ) (lo : z.I ≤ d) (hi : d ≤ z.K) :
      allD 0 z.A 0 z.H d = Tn (z.A+d-1) := by
    rw [singleD (by omega) (by omega) (by omega) (by omega),sub_zero]
  have F : allD 0 z.A 0 z.H z.R =
      Tn (z.A+z.R-1) - Tn (z.A-z.H+z.R-1) - Tn (z.R-1) := by
    rw [allD,tri_zero (by omega : 0-z.H+z.R-1 ≤ 0)]
    simp
  simp only [alt,E,F,G _ (show z.I ≤ z.K by omega) le_rfl,G z.I le_rfl (by omega),
    G z.J (by omega) (by omega),zeroD (by omega : 0 ≤ z.A) (by omega : 0 ≤ z.H)
      (by omega : z.A+z.L ≤ 0),zeroD (by omega : 0 ≤ z.A) (by omega : 0 ≤ z.H)
      (by omega : z.A+ -(n:ℤ) ≤ 0),sub_zero,mul_add,mul_sub]
  repeat rw [tri_eval (by omega)]
  ring

lemma wright (hw : Window n z) :
    lineTotal z.B z.C 0 z.H 0 z.S (-(n:ℤ)) z.L z.I z.J z.K z.R =
      Tn (z.S-z.B) - Tn (z.S-z.C) - Fn (z.S-2*z.B-z.L) := by
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  have E (d : ℤ) : area z.B z.C 0 z.H 0 d = 0 := area_zero (by omega) (by omega) (by omega) d
  have P (d : ℤ) : area z.B z.C 0 z.H z.S d = corner z.B 0 z.S d - corner z.C 0 z.S d := by
    rw [area,corner_zero (by omega : z.S ≤ z.B+z.H),corner_zero (by omega : z.S ≤ z.C+z.H)]
    omega
  have Q (d : ℤ) (h : z.I ≤ d) :
      area z.B z.C 0 z.H z.S d = Tn (z.S-z.B) - Tn (z.S-z.C) := by
    rw [P,corner_tri (by omega) (by omega),corner_tri (by omega) (by omega)]
    simp
  rw [line_alt,alt,alt,E,E,E,E,E,E,Q z.J (by omega),Q z.I le_rfl,Q z.R (by omega),
    Q z.K (by omega),P z.L,P (-(n:ℤ)),corner_pos (by omega) (by omega),
    corner_tri (by omega) (by omega),corner_neg (by omega),corner_neg (by omega)]
  simp only [sub_zero]
  omega

lemma bleft_cut (hw : Window n z) :
    alt (area z.A z.B z.H n z.S) z.L z.I z.J z.K z.R n =
      Fn (z.S+z.K-2*z.H-1) + Fn (z.S-2*z.A-z.R) := by
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  have P (d : ℤ) : area z.A z.B z.H n z.S d = corner z.A z.H z.S d :=
    area_one (by omega) (by omega) (by omega)
  simp only [alt,P]
  rw [corner_empty (by omega : z.I+z.A-z.H < 0) (by omega),
      corner_empty (by omega : z.L+z.A-z.H < 0) (by omega),
      corner_neg (by omega : z.K+z.A-z.H < 0),
      corner_empty (by omega : z.J+z.A-z.H < 0) (by omega),
      corner_tri (by omega : 0 ≤ (n:ℤ)+z.A-z.H) (by omega),
      corner_pos (by omega) (by omega)]
  omega

lemma bleft (hw : Window n z) :
    2*lineTotal z.A z.B z.H n z.S (2*n) z.L z.I z.J z.K z.R n =
      (z.B-z.H+z.K-1)*(z.B-z.H+z.K) - (z.B-z.H+z.J-1)*(z.B-z.H+z.J)
      + ((n:ℤ)-z.A-z.R)*((n:ℤ)-z.A-z.R+1)
      - ((n:ℤ)-z.B-z.R)*((n:ℤ)-z.B-z.R+1)
      - 2*Fn (z.S+z.K-2*z.H-1) - 2*Fn (z.S-2*z.A-z.R) := by
  rw [line_alt,bleft_cut hw]
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  rw [alt_full (n:=n) (by omega) (by omega) (by omega) (by omega) (by omega),
    alt,zeroD (by omega) (by omega) (by omega : z.B+z.I ≤ z.H),
    zeroD (by omega) (by omega) (by omega : z.B+z.L ≤ z.H),
    singleD (by omega) (by omega) (by omega : z.A+z.K ≤ z.H) (by omega),
    singleD (by omega) (by omega) (by omega : z.A+z.J ≤ z.H) (by omega),
    doubleD (by omega) (by omega : z.B+z.R ≤ n)]
  simp only [mul_add,mul_sub]
  rw [fullD (by omega) (by omega) (by omega)]
  repeat rw [tri_eval (by omega)]
  ring

lemma bright (hw : Window n z) :
    2*lineTotal z.C n z.H n z.S (2*n) z.L z.I z.J z.K z.R n =
      2*((n:ℤ)-z.C)*((n:ℤ)-z.H+z.I-z.J+z.K)
      - ((n:ℤ)-z.C)*((n:ℤ)-z.C+1)
      - ((n:ℤ)+z.L-z.H-1)*((n:ℤ)+z.L-z.H) := by
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  have E (d : ℤ) : area z.C n z.H n z.S d = 0 := area_zero (by omega) (by omega) (by omega) d
  rw [line_alt,alt_full (n:=n) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [alt,E,sub_zero,add_zero]
  rw [singleD (by omega) (by omega) (by omega : z.C+z.L ≤ z.H) (by omega),
    doubleD (by omega) (by omega : (n:ℤ)+z.I ≤ n),
    doubleD (by omega) (by omega : (n:ℤ)+z.K ≤ n),
    doubleD (by omega) (by omega : (n:ℤ)+z.J ≤ n)]
  simp only [mul_add,mul_sub]
  rw [fullD (by omega) (by omega) (by omega),fullD (by omega) (by omega) (by omega)]
  repeat rw [tri_eval (by omega)]
  ring
end Ordinary


namespace Ordinary
open FixedBox OddQueens.Model
variable {n : ℕ} {z : Cuts} {v : ℤ}

set_option maxHeartbeats 1800000 in
theorem white_bound (hw : Window n z) : lowW n z ≤ 4 * W n z := by
  have E := wleft hw
  have F := wright hw
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  have Q := stripe_eval (by omega : 0 ≤ z.S-2*z.B-z.L)
  have U := tri_eval (by omega : 0 ≤ z.S-z.B)
  have V := tri_eval (by omega : 0 ≤ z.S-z.C)
  unfold W total lowW
  linarith only [E,F,Q,U,V]

set_option maxHeartbeats 1800000 in
theorem black_bound (hw : Window n z) : lowB n z ≤ 4 * B n z := by
  have E := bleft hw
  have F := bright hw
  obtain ⟨_,ha,hb,hc,hh,hl,hr,hs,hk⟩ := hw
  unfold zone at *
  have U := stripe_eval (by omega : 0 ≤ z.S+z.K-2*z.H-1)
  have V := stripe_eval (by omega : 0 ≤ z.S-2*z.A-z.R)
  unfold B total lowB
  linarith only [E,F,U,V]

def floorW (n : ℕ) (z : Cuts) :=
  84*(n:ℤ)^2 + 24*(n:ℤ) + Numeric.four true (scaled n z) + 144
def floorB (n : ℕ) (z : Cuts) :=
  84*(n:ℤ)^2 - 24*(n:ℤ) + Numeric.four false (scaled n z) + 72

theorem inequalities (hw : Window n z)
    (h : 2*(z.S+z.H+3*z.A-2*z.B+3*z.C+2*z.L-3*(z.I-z.J+z.K)+2*z.R) =
       7*(n:ℤ)+1) : floorW n z ≤ 576 * W n z ∧ floorB n z ≤ 576 * B n z := by
  unfold floorW floorB
  rw [← lowW_eq h,← lowB_eq h]
  have w := white_bound hw
  have b := black_bound hw
  omega

theorem for_lattice (odd : n % 2 = 1) {u : Index → ℤ}
    (hw : Window n (decode n u)) :
    floorW n (decode n u) ≤ 576 * W n (decode n u) ∧
    floorB n (decode n u) ≤ 576 * B n (decode n u) := by
  apply inequalities hw
  obtain ⟨m,eq⟩ := affine_lattice odd u
  rw [m]
  exact eq

/-- The two quadratic lower bounds apply to a single position. -/
theorem geometric (odd : n % 2 = 1) {u : Index → ℤ}
    (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ)) (inside : Inside n v u) :
    ∃ w b : ℕ, Coexist n w b ∧
    floorW n (decode n u) ≤ 576*(w:ℤ) ∧ floorB n (decode n u) ≤ 576*(b:ℤ) := by
  have h := window large small inside
  obtain ⟨w,b,hc,ew,eb⟩ := placement (ordered h)
  refine ⟨w,b,hc,?_⟩
  rw [ew,eb]
  exact for_lattice odd h

theorem geometric_quotas (odd : n % 2 = 1) {u : Index → ℤ}
    (large : 1000000 ≤ v) (small : 10000*v ≤ (n:ℤ)) (inside : Inside n v u)
    {w b : ℕ} (h : 576*(w:ℤ) ≤ floorW n (decode n u))
    (k : 576*(b:ℤ) ≤ floorB n (decode n u)) : Coexist n w b := by
  obtain ⟨_,_,hc,ew,eb⟩ := geometric odd large small inside
  exact OddQueens.Opt.trim hc (by omega) (by omega)
end Ordinary


/-!
Enclosing the ray to half a thousandth suffices. The exact ray itself
can be irrational. Its scale only needs to be within one of an integer.
-/
open FixedBox
namespace Ordinary
lemma center_size : ∀ i, |center i| ≤ 2000 := by decide +kernel

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {v : ℤ} {r : Index → R} {τ x : R} {n : ℕ}

def AxisBounds (r : Index → R) : Prop :=
  ∀ i, |2*(1000*r i - (center i:R))| ≤ 1

theorem near_ray (large : 1000000 ≤ v) (ray : AxisBounds r)
    (close : |τ-(v:R)| ≤ 1) : Near v (fun j => τ*r j) := by
  intro i
  have hv : (1000000:R) ≤ (v:R) := by exact_mod_cast large
  have av : |τ| ≤ (v:R)+1 := by
    rw [abs_le]
    have a := abs_le.mp close
    constructor <;> linarith only [a.1,a.2,hv]
  have h : |(center i:R)| ≤ 2000 := by exact_mod_cast center_size i
  have one : |τ * (2*(1000*r i - (center i:R)))| ≤ (v:R)+1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ray i)).trans av
  have two : |(τ-(v:R)) * (center i:R)| ≤ 2000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) close).trans h
  rw [Int.cast_mul,abs_le]
  have p := abs_le.mp one
  have q := abs_le.mp two
  constructor <;> linarith only [p.1,p.2,q.1,q.2,hv]

theorem scale_exists (big : 223600000000000 ≤ x) (sq : x*x = (n:R))
    (lo : x ≤ 10*τ) (hi : τ ≤ x)
    (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1) :
    ∃ v : ℤ, 1000000 ≤ v ∧ 10000*v ≤ (n:ℤ) ∧ |τ-(v:R)| ≤ 1 := by
  obtain ⟨v,hv⟩ := nearest τ
  have p := abs_le.mp hv
  have xp : 0 ≤ x := by linarith only [big]
  have sqlo := mul_le_mul_of_nonneg_right big xp
  refine ⟨v,?_,?_,?_⟩
  · have e : (1000000:R) ≤ (v:R) := by linarith only [lo,big,p.1]
    exact_mod_cast e
  · have e : (10000:R)*(v:R) ≤ (n:R) := by linarith only [hi,p.2,sq,sqlo,big]
    exact_mod_cast e
  · rw [abs_le]
    constructor <;> linarith only [p.1,p.2]
end Ordinary

/-!
Both finite counts disappear from the lower analytic assumption. The
last inequality needed for each colour is about a specified quadratic
polynomial in the rounded coordinates, the ray and the signed errors.
-/
open FixedBox OddQueens.Model
namespace Ordinary
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ} {v : ℤ} {x T τ : R} {g : Dir → R} {goal r : Index → R}

def Taylor (n : ℕ) (x T : R) (goal : Index → R) (g : Dir → R) : Prop :=
  ∀ (u : Index → ℤ) (e : Dir → R), e none = 1 →
    (∀ i, |e i| ≤ 1) → Motion n goal u e →
    144*(1000*(4*T+quad (coeff R true) e)-172*x*|lin (directional g) e|) ≤
      1000*(floorW n (decode n u):R) ∧
    144*(1000*(4*T+quad (coeff R false) e)-172*x*|lin (directional g) e|) ≤
      1000*(floorB n (decode n u):R)

lemma price_scalar {q c : R} {p w : ℤ} (h : p ≤ 576*w)
    (a : 144*(1000*q-c) ≤ 1000*(p:R)) : 1000*q ≤ 4000*(w:R)+c := by
  have hh : (p:R) ≤ 576*(w:R) := by exact_mod_cast h
  linarith only [hh,a]

theorem price_of_taylor (odd : n % 2 = 1) (large : 1000000 ≤ v)
    (small : 10000*v ≤ (n:ℤ)) (ht : Taylor n x T goal g) : Price n v x T goal g := by
  intro u e inside h0 he hm
  obtain ⟨pw,pb⟩ := for_lattice odd (window large small inside)
  obtain ⟨aw,ab⟩ := ht u e h0 he hm
  exact ⟨price_scalar pw aw, price_scalar pb ab⟩

lemma xbig (big : 5*10^28 ≤ n) (pos : 0 ≤ x) (sq : x*x = (n:R)) :
    223600000000000 ≤ x := by
  have low : (50000000000000000000000000000:R) ≤ (n:R) := by exact_mod_cast big
  by_contra h
  have e := mul_le_mul_of_nonneg_left (le_of_not_ge h) pos
  linarith only [e,h,low,sq]

/-- Simultaneous quadratic lower bounds for the rounded construction,
independent of any evaluation of the gradient, optimum, or Taylor terms. -/
theorem ray_placement (odd : n % 2 = 1) (big : 5*10^28 ≤ n)
    (pos : 0 ≤ x) (sq : x*x = (n:R)) (lo : x ≤ 10*τ) (hi : τ ≤ x)
    (ray : AxisBounds r) (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1) :
    ∃ (u : Index → ℤ) (e : Dir → R), Window n (decode n u) ∧
      e none = 1 ∧ (∀ i, |e i| ≤ 1) ∧ Motion n (fun j => τ*r j) u e ∧
      ∃ w b : ℕ, Coexist n w b ∧ (w:ℤ) = W n (decode n u) ∧ (b:ℤ) = B n (decode n u) ∧
        floorW n (decode n u) ≤ 576*(w:ℤ) ∧ floorB n (decode n u) ≤ 576*(b:ℤ) := by
  obtain ⟨v,large,small,hclose⟩ := scale_exists (xbig big pos sq) sq lo hi nearest
  obtain ⟨u,e,_,hw,h0,he,hm,w,b,hc,ew,eb⟩ :=
    rounded large small (near_ray large ray hclose) nearest
  refine ⟨u,e,hw,h0,he,hm,w,b,hc,ew,eb,?_⟩
  rw [ew,eb]
  exact for_lattice odd hw

theorem analytic_lower (odd : n % 2 = 1) (big : 5*10^28 ≤ n)
    (pos : 0 ≤ x) (sq : x*x = (n:R)) (lo : x ≤ 10*τ) (hi : τ ≤ x)
    (ray : AxisBounds r) (hg : Enclosed g)
    (nearest : ∀ t : R, ∃ z : ℤ, |2*((z:R)-t)| ≤ 1)
    (ht : Taylor n x T (fun j => τ*r j) g) :
    let h : R := 16600 + 31*x/10^12
    0 ≤ h ∧ T ≤ (A250000 n:R)+h ∧ 10^9*(h+200000) ≤ x := by
  obtain ⟨v,large,small,hclose⟩ := scale_exists (xbig big pos sq) sq lo hi nearest
  exact lower_input big pos sq large small (near_ray large ray hclose) hg nearest
    (price_of_taylor odd large small ht)

end Ordinary
