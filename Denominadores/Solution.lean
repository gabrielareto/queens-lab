module
public import Std
@[expose] public section


/-!
Four fixed witnesses for vertices of rider arrangements on the closed unit board.
Coordinates in the tables are *numerators* over a single positive integer d.
The linear certificates allow competitors in any torsion-free additive abelian group.
-/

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

theorem cast_inj {a b : Int} (e : (a : K) = (b : K)) : a = b := by
  simpa only [Int.natCast_zero, Int.emod_zero] using (IsCharP.intCast_ext_iff 0).mp e

theorem cast_ne_zero (hd : 0 < d) : (d : K) ≠ 0 := by
  intro e
  rw [← Ring.intCast_zero] at e
  exact Int.ne_of_gt hd (cast_inj e)

private theorem div_bounds {a : Int} (hd : 0 < d) (ha : 0 ≤ a) (hb : a ≤ d) :
    0 ≤ (a : K) / d ∧ (a : K) / d ≤ 1 := by
  have hp := OrderedRing.pos_intCast_of_pos (R := K) d hd
  constructor
  · rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hp, Semiring.zero_mul,
      Field.div_mul_cancel (cast_ne_zero hd)]
    exact OrderedRing.nonneg_intCast_of_nonneg a ha
  · rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hp, Semiring.one_mul,
      Field.div_mul_cancel (cast_ne_zero hd), ← OrderedAdd.sub_nonneg_iff, ← Ring.intCast_sub]
    exact OrderedRing.nonneg_intCast_of_nonneg _ (by omega)

theorem div_inj {a b : Int} (hd : 0 < d) (e : (a : K) / d = (b : K) / d) :
    a = b := by
  have h := congrArg (· * (d : K)) e
  rw [Field.div_mul_cancel (cast_ne_zero hd), Field.div_mul_cancel (cast_ne_zero hd)] at h
  exact cast_inj h

theorem integral_iff (hd : 0 < d) (a m : Int) :
    (∃ b : Int, (m : K) * ((a : K) / d) = (b : K)) ↔ d ∣ m * a := by
  rw [Field.mul_div, ← Ring.intCast_mul]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, cast_inj (K := K) ?_⟩
    rw [Ring.intCast_mul d b, CommSemiring.mul_comm (d : K), ← hb, Field.div_mul_cancel (cast_ne_zero hd)]
  · intro hm
    exact ⟨(m * a) / d, (Field.intCast_div_of_dvd hm (cast_ne_zero hd)).symm⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem line_div (v : Point) (i : Fin q) :
    line v (normalize K P d i) = ((line v (P i) : Int) : K) / d := by
  change v.2 • (((P i).1 : K) / d) - v.1 • (((P i).2 : K) / d) =
    ((v.2 * (P i).1 - v.1 * (P i).2 : Int) : K) / d
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Field.mul_div,
    Field.mul_div, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul]
  simp only [Field.div_eq_mul_inv, Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul]

private theorem pullback {X : Fin q → K × K} (hd : 0 < d)
    (h : Active M (normalize K P d) 1 1 X) : Active M P d 1 X where
  left i e := h.left i (by simp only [normalize, e, Ring.intCast_zero,
    Field.div_eq_mul_inv, Semiring.zero_mul])
  bottom i e := h.bottom i (by simp only [normalize, e, Ring.intCast_zero,
    Field.div_eq_mul_inv, Semiring.zero_mul])
  right i e := h.right i (by simp only [normalize, e, Field.div_eq_mul_inv,
    Field.mul_inv_cancel (cast_ne_zero hd)])
  top i e := h.top i (by simp only [normalize, e, Field.div_eq_mul_inv,
    Field.mul_inv_cancel (cast_ne_zero hd)])
  attack v hv i j hij e := h.attack v hv i j hij (by rw [line_div, line_div, e])

private theorem solve_coord {a : Int} {x : K} (hd : 0 < d)
    (e : d • x = a • (1 : K)) : x = (a : K) / d := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Semiring.mul_one] at e
  rw [← e, CommSemiring.mul_comm, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.mul_inv_cancel (cast_ne_zero hd), Semiring.mul_one]

/-- Each certificate yields a vertex with its exact least denominator over
every linearly ordered field, including the unit board over the rationals. -/
theorem IsVertex.unitBoard (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
    (h : IsVertex M P d) : UnitVertex M (normalize K P d) d where
  positive := h.positive
  inside i := by
    obtain ⟨ax, bx, ay, by'⟩ := h.inside i
    exact ⟨(div_bounds h.positive ax bx).1, (div_bounds h.positive ax bx).2,
      div_bounds h.positive ay by'⟩
  distinct i j e := by
    apply h.distinct
    exact Prod.ext (div_inj h.positive (congrArg Prod.fst e))
      (div_inj h.positive (congrArg Prod.snd e))
  denominator m := by
    simp only [normalize, integral_iff h.positive]
    exact h.denominator m
  isolated X hX := by
    letI : NoNatZeroDivisors K := Field.noNatZeroDivisors.ofIsCharPZero
    have hs := h.isolated K 1 X (pullback h.positive hX)
    funext i
    exact Prod.ext (solve_coord h.positive (hs i).1) (solve_coord h.positive (hs i).2)

end UnitBoard

private theorem clears_of_dvd {P : Placement q} {d m : Int} (h : d ∣ m) :
    Clears P d m :=
  fun _ => ⟨Int.dvd_mul_of_dvd_left h, Int.dvd_mul_of_dvd_left h⟩

private def Scaled {A : Type} [IntModule A] (u : A) (d : Int)
    (p : A × A) (x y : Int) : Prop :=
  d • p.1 = x • u ∧ d • p.2 = y • u

def rider : List Point := [(1,0), (1,1), (2,1), (3,2)]
def trident : List Point := [(0,1), (1,1), (-1,1)]
def semiqueen : List Point := [(1,0), (0,1), (-1,1)]

def rider4 : Placement 4 :=
  [(0,0), (8,4), (2,0), (8,3)].get

theorem rider4_vertex : IsVertex rider rider4 8 where
  positive := by decide
  inside := by decide
  distinct := by decide
  denominator := by
    intro m
    refine ⟨fun h => ?_, clears_of_dvd⟩
    have hu : 8 ∣ m * 3 := (h 3).2
    omega
  isolated := by
    intro A inst cancel u X h
    have l0 := h.left 0 rfl
    have b0 := h.bottom 0 rfl
    have r1 := h.right 1 rfl
    have b2 := h.bottom 2 rfl
    have r3 := h.right 3 rfl
    have a1 := h.attack (2,1) (by decide) 1 0 (by decide) (by decide)
    have a2 := h.attack (2,1) (by decide) 3 2 (by decide) (by decide)
    have a3 := h.attack (3,2) (by decide) 2 1 (by decide) (by decide)
    clear h
    simp only [line] at a1 a2 a3
    have ri : ∀ i : Fin 4,
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    intro i
    rcases ri i with rfl | rfl | rfl | rfl
    · change Scaled u 8 (X 0) 0 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 1) 8 4
      unfold Scaled
      grind
    · change Scaled u 8 (X 2) 2 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 3) 8 3
      unfold Scaled
      grind

def trident7 : Placement 7 :=
  [(0,0), (8,0), (4,4), (4,0), (2,2), (2,0), (1,1)].get

theorem trident7_vertex : IsVertex trident trident7 8 where
  positive := by decide
  inside := by decide
  distinct := by decide
  denominator := by
    intro m
    refine ⟨fun h => ?_, clears_of_dvd⟩
    have hu : 8 ∣ m * 1 := (h 6).1
    rwa [Int.mul_one] at hu
  isolated := by
    intro A inst cancel u X h
    have l0 := h.left 0 rfl
    have b0 := h.bottom 0 rfl
    have r1 := h.right 1 rfl
    have b1 := h.bottom 1 rfl
    have b3 := h.bottom 3 rfl
    have b5 := h.bottom 5 rfl
    have a1 := h.attack (0,1) (by decide) 3 2 (by decide) (by decide)
    have a2 := h.attack (0,1) (by decide) 5 4 (by decide) (by decide)
    have a3 := h.attack (1,1) (by decide) 2 0 (by decide) (by decide)
    have a4 := h.attack (1,1) (by decide) 4 0 (by decide) (by decide)
    have a5 := h.attack (1,1) (by decide) 6 0 (by decide) (by decide)
    have a6 := h.attack (-1,1) (by decide) 2 1 (by decide) (by decide)
    have a7 := h.attack (-1,1) (by decide) 4 3 (by decide) (by decide)
    have a8 := h.attack (-1,1) (by decide) 6 5 (by decide) (by decide)
    clear h
    simp only [line] at a1 a2 a3 a4 a5 a6 a7 a8
    have ri : ∀ i : Fin 7,
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
    intro i
    rcases ri i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Scaled u 8 (X 0) 0 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 1) 8 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 2) 4 4
      unfold Scaled
      grind
    · change Scaled u 8 (X 3) 4 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 4) 2 2
      unfold Scaled
      grind
    · change Scaled u 8 (X 5) 2 0
      unfold Scaled
      grind
    · change Scaled u 8 (X 6) 1 1
      unfold Scaled
      grind

def semiqueen10 : Placement 10 :=
  [(0,4), (2,2), (4,0), (1,5), (2,4),
   (4,2), (0,9), (4,5), (0,5), (1,4)].get

theorem semiqueen10_vertex : IsVertex semiqueen semiqueen10 9 where
  positive := by decide
  inside := by decide
  distinct := by decide
  denominator := by
    intro m
    refine ⟨fun h => ?_, clears_of_dvd⟩
    have hu : 9 ∣ m * 1 := (h 3).1
    rwa [Int.mul_one] at hu
  isolated := by
    intro A inst cancel u X h
    have l0 := h.left 0 rfl
    have b2 := h.bottom 2 rfl
    have l6 := h.left 6 rfl
    have t6 := h.top 6 rfl
    have l8 := h.left 8 rfl
    have a1 := h.attack (1,0) (by decide) 4 0 (by decide) (by decide)
    have a2 := h.attack (1,0) (by decide) 5 1 (by decide) (by decide)
    have a3 := h.attack (1,0) (by decide) 7 3 (by decide) (by decide)
    have a4 := h.attack (1,0) (by decide) 8 3 (by decide) (by decide)
    have a5 := h.attack (1,0) (by decide) 9 0 (by decide) (by decide)
    have a6 := h.attack (0,1) (by decide) 4 1 (by decide) (by decide)
    have a7 := h.attack (0,1) (by decide) 5 2 (by decide) (by decide)
    have a8 := h.attack (0,1) (by decide) 7 2 (by decide) (by decide)
    have a9 := h.attack (0,1) (by decide) 9 3 (by decide) (by decide)
    have a10 := h.attack (-1,1) (by decide) 1 0 (by decide) (by decide)
    have a11 := h.attack (-1,1) (by decide) 2 0 (by decide) (by decide)
    have a12 := h.attack (-1,1) (by decide) 4 3 (by decide) (by decide)
    have a13 := h.attack (-1,1) (by decide) 5 3 (by decide) (by decide)
    have a14 := h.attack (-1,1) (by decide) 7 6 (by decide) (by decide)
    have a15 := h.attack (-1,1) (by decide) 9 8 (by decide) (by decide)
    clear h
    simp only [line] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    have ri : ∀ i : Fin 10,
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide
    intro i
    rcases ri i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Scaled u 9 (X 0) 0 4
      unfold Scaled
      grind
    · change Scaled u 9 (X 1) 2 2
      unfold Scaled
      grind
    · change Scaled u 9 (X 2) 4 0
      unfold Scaled
      grind
    · change Scaled u 9 (X 3) 1 5
      unfold Scaled
      grind
    · change Scaled u 9 (X 4) 2 4
      unfold Scaled
      grind
    · change Scaled u 9 (X 5) 4 2
      unfold Scaled
      grind
    · change Scaled u 9 (X 6) 0 9
      unfold Scaled
      grind
    · change Scaled u 9 (X 7) 4 5
      unfold Scaled
      grind
    · change Scaled u 9 (X 8) 0 5
      unfold Scaled
      grind
    · change Scaled u 9 (X 9) 1 4
      unfold Scaled
      grind

def semiqueen12 : Placement 12 :=
  [(0,4), (1,3), (2,2), (1,4), (2,3), (5,0),
   (0,14), (5,9), (0,2), (2,0), (0,9), (5,4)].get

theorem semiqueen12_vertex : IsVertex semiqueen semiqueen12 14 where
  positive := by decide
  inside := by decide
  distinct := by decide
  denominator := by
    intro m
    refine ⟨fun h => ?_, clears_of_dvd⟩
    have hu : 14 ∣ m * 1 := (h 1).1
    rwa [Int.mul_one] at hu
  isolated := by
    intro A inst cancel u X h
    have l0 := h.left 0 rfl
    have b5 := h.bottom 5 rfl
    have l6 := h.left 6 rfl
    have t6 := h.top 6 rfl
    have l8 := h.left 8 rfl
    have b9 := h.bottom 9 rfl
    have l10 := h.left 10 rfl
    have a1 := h.attack (1,0) (by decide) 3 0 (by decide) (by decide)
    have a2 := h.attack (1,0) (by decide) 4 1 (by decide) (by decide)
    have a3 := h.attack (1,0) (by decide) 8 2 (by decide) (by decide)
    have a4 := h.attack (1,0) (by decide) 10 7 (by decide) (by decide)
    have a5 := h.attack (1,0) (by decide) 11 0 (by decide) (by decide)
    have a6 := h.attack (0,1) (by decide) 3 1 (by decide) (by decide)
    have a7 := h.attack (0,1) (by decide) 4 2 (by decide) (by decide)
    have a8 := h.attack (0,1) (by decide) 7 5 (by decide) (by decide)
    have a9 := h.attack (0,1) (by decide) 9 2 (by decide) (by decide)
    have a10 := h.attack (0,1) (by decide) 11 5 (by decide) (by decide)
    have a11 := h.attack (-1,1) (by decide) 1 0 (by decide) (by decide)
    have a12 := h.attack (-1,1) (by decide) 2 0 (by decide) (by decide)
    have a13 := h.attack (-1,1) (by decide) 4 3 (by decide) (by decide)
    have a14 := h.attack (-1,1) (by decide) 5 3 (by decide) (by decide)
    have a15 := h.attack (-1,1) (by decide) 7 6 (by decide) (by decide)
    have a16 := h.attack (-1,1) (by decide) 9 8 (by decide) (by decide)
    have a17 := h.attack (-1,1) (by decide) 11 10 (by decide) (by decide)
    clear h
    simp only [line] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have ri : ∀ i : Fin 12,
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by decide
    intro i
    rcases ri i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Scaled u 14 (X 0) 0 4
      unfold Scaled
      grind
    · change Scaled u 14 (X 1) 1 3
      unfold Scaled
      grind
    · change Scaled u 14 (X 2) 2 2
      unfold Scaled
      grind
    · change Scaled u 14 (X 3) 1 4
      unfold Scaled
      grind
    · change Scaled u 14 (X 4) 2 3
      unfold Scaled
      grind
    · change Scaled u 14 (X 5) 5 0
      unfold Scaled
      grind
    · change Scaled u 14 (X 6) 0 14
      unfold Scaled
      grind
    · change Scaled u 14 (X 7) 5 9
      unfold Scaled
      grind
    · change Scaled u 14 (X 8) 0 2
      unfold Scaled
      grind
    · change Scaled u 14 (X 9) 2 0
      unfold Scaled
      grind
    · change Scaled u 14 (X 10) 0 9
      unfold Scaled
      grind
    · change Scaled u 14 (X 11) 5 4
      unfold Scaled
      grind

end RiderVertices


/-!
A denominator bound for integral copies of isolated configurations.
The proof uses only active equalities, without assuming that P lies in
the box, that points are distinct, or that the index type is nonempty.
-/

namespace RiderVertices

variable {q : Nat}

/-- Integer consequences of uniqueness of the active equations. -/
def IntRigid (M : List Point) (P : Placement q) (d : Int) : Prop :=
  ∀ (u : Int) (X : Placement q), Active M P d u X →
    ∀ i, d * (X i).1 = (P i).1 * u ∧ d * (X i).2 = (P i).2 * u

theorem Isolated.intRigid {M : List Point} {P : Placement q} {d : Int}
    (hi : Isolated M P d) : IntRigid M P d := hi Int

section UnitToInteger

open Lean.Grind Std
attribute [local instance] Ring.intCast

variable {M : List Point} {P X : Placement q} {d u : Int}

/-- Convert a competitor at scale u to one at scale d, without
dividing by u. The case u = 0 includes infinitesimal translations. -/
private def combine (P X : Placement q) (d u : Int) : Placement q :=
  fun i => ((1-u) * (P i).1 + d * (X i).1, (1-u) * (P i).2 + d * (X i).2)

private theorem line_combine (v : Point) (i : Fin q) :
    line v (combine P X d u i) = (1-u) * line v (P i) + d * line v (X i) := by
  change v.2 * ((1-u) * (P i).1 + d * (X i).1) -
      v.1 * ((1-u) * (P i).2 + d * (X i).2) =
    (1-u) * (v.2 * (P i).1 - v.1 * (P i).2) + d * (v.2 * (X i).1 - v.1 * (X i).2)
  grind

private theorem combine_active (h : Active M P d u X) :
    Active M P d d (combine P X d u) where
  left i e := by simp [combine, e, h.left i e]
  bottom i e := by simp [combine, e, h.bottom i e]
  right i e := by
    simp only [combine, e, h.right i e]
    grind
  top i e := by
    simp only [combine, e, h.top i e]
    grind
  attack v hv i j hij e := by
    rw [line_combine, line_combine, e, h.attack v hv i j hij e]

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem at_zero {a : Int} (hd : 0 < d) :
    (a : K) / d = 0 ↔ a = 0 := by
  have ez : ((0 : Int) : K) / d = 0 := by
    rw [Ring.intCast_zero, Field.div_eq_mul_inv, Semiring.zero_mul]
  exact ⟨fun h => div_inj hd (h.trans ez.symm), fun h => by rw [h, ez]⟩

private theorem at_one {a : Int} (hd : 0 < d) :
    (a : K) / d = 1 ↔ a = d := by
  have eo : (d : K) / d = 1 := by
    rw [Field.div_eq_mul_inv, Field.mul_inv_cancel (cast_ne_zero hd)]
  exact ⟨fun h => div_inj hd (h.trans eo.symm), fun h => by rw [h, eo]⟩

private theorem normalize_active (hd : 0 < d) (h : Active M P d d X) :
    Active M (normalize K P d) 1 1 (normalize K X d) where
  left i e := (at_zero hd).mpr (h.left i ((at_zero hd).mp e))
  bottom i e := (at_zero hd).mpr (h.bottom i ((at_zero hd).mp e))
  right i e := (at_one hd).mpr (h.right i ((at_one hd).mp e))
  top i e := (at_one hd).mpr (h.top i ((at_one hd).mp e))
  attack v hv i j hij e := by
    rw [line_div, line_div] at e ⊢
    rw [h.attack v hv i j hij (div_inj hd e)]

/-- Uniqueness over any ordered field forces integer rigidity, even
with repeated labels. Neither bounds nor distinctness are assumed. -/
theorem intRigid_of_unit (hd : 0 < d)
    (h : ∀ Y : Fin q → K × K, Active M (normalize K P d) 1 1 Y → Y = normalize K P d) :
    IntRigid M P d := by
  intro u X hX i
  have e := congrFun (h _ (normalize_active hd (combine_active hX))) i
  have ei : combine P X d u i = P i :=
    Prod.ext (div_inj hd (congrArg Prod.fst e)) (div_inj hd (congrArg Prod.snd e))
  have ex := congrArg Prod.fst ei
  have ey := congrArg Prod.snd ei
  simp only [combine] at ex ey
  grind

end UnitToInteger

/-- A common rational scale and independent translations of the two axes.
The coefficient b of the integral copy may even vanish. -/
def Similar (P B : Placement q) : Prop :=
  ∃ a b c e : Int, a ≠ 0 ∧ ∀ i,
    a * (P i).1 = b * (B i).1 + c ∧
    a * (P i).2 = b * (B i).2 + e

/-- All signed coordinate differences are bounded, in both index orders. -/
def SpanLE (B : Placement q) (L : Int) : Prop :=
  ∀ i j, (B i).1 - (B j).1 ≤ L ∧ (B i).2 - (B j).2 ≤ L

private theorem constant_active {M : List Point} {P : Placement q} {d u x y : Int}
    (hl : ∀ i, (P i).1 = 0 → x = 0) (hr : ∀ i, (P i).1 = d → x = u)
    (hb : ∀ i, (P i).2 = 0 → y = 0) (ht : ∀ i, (P i).2 = d → y = u) :
    Active M P d u (fun _ => (x,y)) :=
  ⟨hl, hr, hb, ht, fun _ _ _ _ _ _ => rfl⟩

/-- On an axis missing at least one boundary, a constant coordinate
satisfies all active boundary equations at unit scale. -/
private theorem constant_axis {f : Fin q → Int} {d : Int}
    (h : ¬ ∃ i j, f i = d ∧ f j = 0) :
    ∃ x : Int, (∀ i, f i = 0 → x = 0) ∧ (∀ i, f i = d → x = 1) := by
  by_cases hh : ∃ i, f i = d
  · obtain ⟨i, hi⟩ := hh
    exact ⟨1, fun j hj => (h ⟨i,j,hi,hj⟩).elim, fun _ _ => rfl⟩
  · exact ⟨0, fun _ _ => rfl, fun i hi => (hh ⟨i,hi⟩).elim⟩

/-- If neither axis spans the box, a constant unit-scale solution
clears the denominator. This argument also covers an empty table. -/
private theorem full_axis {M : List Point} {P : Placement q} {d : Int}
    (hi : IntRigid M P d) (hc : ∀ m : Int, Clears P d m ↔ d ∣ m) (hd : 1 < d) :
    ∃ i j, ((P i).1 = d ∧ (P j).1 = 0) ∨ ((P i).2 = d ∧ (P j).2 = 0) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, hl, hr⟩ := constant_axis (f := fun i => (P i).1) (d := d)
    (fun ⟨i,j,h⟩ => hn ⟨i,j,.inl h⟩)
  obtain ⟨y, hb, ht⟩ := constant_axis (f := fun i => (P i).2) (d := d)
    (fun ⟨i,j,h⟩ => hn ⟨i,j,.inr h⟩)
  have hc1 : Clears P d 1 := by
    intro i
    have H := hi 1 (fun _ => (x,y)) (constant_active hl hr hb ht) i
    change d * x = (P i).1 * 1 ∧ d * y = (P i).2 * 1 at H
    exact ⟨⟨x, by simpa using H.1.symm⟩, ⟨y, by simpa using H.2.symm⟩⟩
  have := Int.le_of_dvd (by decide : (0 : Int) < 1) ((hc 1).mp hc1)
  omega

/-- Without an anchor on an axis we could translate in that direction
while keeping all active equations at scale zero. -/
private theorem anchors {M : List Point} {P : Placement q} {d : Int}
    (hd : 0 < d) (hi : IntRigid M P d) (i : Fin q) :
    (∃ j, (P j).1 = 0 ∨ (P j).1 = d) ∧ (∃ j, (P j).2 = 0 ∨ (P j).2 = d) := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have H := (hi 0 (fun _ => (1,0)) (constant_active
      (fun j h => (hn ⟨j,.inl h⟩).elim) (fun j h => (hn ⟨j,.inr h⟩).elim)
      (fun _ _ => rfl) (fun _ _ => rfl)) i).1
    change d * 1 = (P i).1 * 0 at H
    omega
  · apply Classical.byContradiction
    intro hn
    have H := (hi 0 (fun _ => (0,1)) (constant_active
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun j h => (hn ⟨j,.inl h⟩).elim) (fun j h => (hn ⟨j,.inr h⟩).elim)) i).2
    change d * 1 = (P i).2 * 0 at H
    omega

/-- Subtracting the anchored coordinate removes the translation.
The same signed multiplier K can then be used on both axes. -/
private theorem clears_axis {a b c d K : Int} (ha : a ≠ 0) (hk : a * d = b * K)
    (f g : Fin q → Int) (hs : ∀ i, a * f i = b * g i + c)
    (h : ∃ j, f j = 0 ∨ f j = d) (i : Fin q) : d ∣ K * f i := by
  obtain ⟨j, hj⟩ := h
  have si := hs i
  have sj := hs j
  have eq : K * (f i - f j) = d * (g i - g j) := by
    apply Int.eq_of_mul_eq_mul_left ha
    grind
  rcases hj with hj | hj
  · exact ⟨g i - g j, by simpa [hj] using eq⟩
  · exact ⟨g i - g j + K, by grind⟩

/-- A nontrivial reduced denominator divides a nonzero signed coordinate
difference of the integral copy, hence cannot exceed its span. -/
theorem span_bound {M : List Point} {P B : Placement q} {d L : Int}
    (hd : 0 < d) (hi : IntRigid M P d)
    (hc : ∀ m : Int, Clears P d m ↔ d ∣ m) (hL : 1 ≤ L)
    (hB : SpanLE B L) (hs : Similar P B) : d ≤ L := by
  by_cases small : d ≤ 1
  · omega
  obtain ⟨i,j,hij⟩ := full_axis hi hc (by omega)
  obtain ⟨hx,hy⟩ := anchors hd hi i
  obtain ⟨a,b,c,e,ha,h⟩ := hs
  obtain ⟨K,hk,hu,hl⟩ : ∃ K, a * d = b * K ∧ K ≤ L ∧ -K ≤ L := by
    have si := h i
    have sj := h j
    have upper := hB i j
    have lower := hB j i
    rcases hij with h₁ | h₂
    · exact ⟨(B i).1 - (B j).1, by grind, upper.1, by omega⟩
    · exact ⟨(B i).2 - (B j).2, by grind, upper.2, by omega⟩
  have hn : K ≠ 0 := by
    intro hz
    exact Int.mul_ne_zero ha (by omega : d ≠ 0) (by simpa [hz] using hk)
  have hdK : d ∣ K := (hc K).mp fun s =>
    ⟨clears_axis ha hk (fun t => (P t).1) (fun t => (B t).1) (fun t => (h t).1) hx s,
     clears_axis ha hk (fun t => (P t).2) (fun t => (B t).2) (fun t => (h t).2) hy s⟩
  by_cases pos : 0 < K
  · exact Int.le_trans (Int.le_of_dvd pos hdK) hu
  · exact Int.le_trans (Int.le_of_dvd (by omega : 0 < -K) (Int.dvd_neg.mpr hdK)) hl

end RiderVertices


/-! Scale-free comparison with the arrays in Chaiken, Hanusa and Zaslavsky.
    All coordinates and all allowed translations are handled exactly. -/

namespace RiderVertices
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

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

theorem trident_spans : ∀ j k : Fin 3, j ≠ k → SpanLE (image 7 T j k) 7 := by
  unfold SpanLE
  decide +kernel

theorem semi_spans : ∀ j k : Fin 3, j ≠ k → SpanLE (image 10 S j k) 8 := by
  unfold SpanLE
  decide +kernel

theorem semi12_spans : ∀ j k : Fin 3, j ≠ k → SpanLE (image 12 S j k) 13 := by
  unfold SpanLE
  decide +kernel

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

def shape (A B C D : Point) : Placement 4 :=
  [(0,0), mulPt (det A C * det B D) B, mulPt (det A B * det B D) C,
   mulPt (det A B * det B C) D].get

theorem shape_table : ∀ a b c d : Fin 4, order4 a b c d →
    let A := moves4 a
    let B := moves4 b
    let C := moves4 c
    let D := moves4 d
    let Q := shape A B C D
    (Q 1).1 ≠ (Q 0).1 ∧ det A C ≠ 0 ∧ det B D ≠ 0 ∧ B.1 ≠ 0 ∧
    Twist A B C D Q ∧ SpanLE Q 7 := by
  unfold order4 Twist SpanLE
  decide +kernel

private theorem intersection (u v W : Point) (ne : det u v ≠ 0)
    (hu : det u W = 0) (hv : det v W = 0) : W.1 = 0 ∧ W.2 = 0 := by
  unfold det at *
  have h1 : (u.1*v.2-u.2*v.1)*W.1 = 0 := by grind
  have h2 : (u.1*v.2-u.2*v.1)*W.2 = 0 := by grind
  exact ⟨(Int.mul_eq_zero.mp h1).resolve_left ne, (Int.mul_eq_zero.mp h2).resolve_left ne⟩

private def remPt (P Q : Placement 4) (a b : Int) (i : Fin 4) : Point :=
 (a*((P i).1-(P 0).1) - b*((Q i).1-(Q 0).1),
  a*((P i).2-(P 0).2) - b*((Q i).2-(Q 0).2))

private theorem move_rem (P Q : Placement 4) (a b : Int) (i j : Fin 4) (v : Point)
    (hp : runs v (P i) (P j)) (hq : runs v (Q i) (Q j))
    (h : (remPt P Q a b j).1 = 0 ∧ (remPt P Q a b j).2 = 0) :
    det v (remPt P Q a b i) = 0 := by
  have he : det v (remPt P Q a b i) = det v (remPt P Q a b j) := by
    unfold det remPt
    unfold runs at hp hq
    simp only
    grind
  rw [he]
  unfold det
  rw [h.1,h.2]
  simp

/-- Completeness, including coincident points. -/
theorem twist_similar (A B C D : Point) (P Q : Placement 4)
    (hp : Twist A B C D P) (hq : Twist A B C D Q)
    (h1 : (Q 1).1 ≠ (Q 0).1) (hac : det A C ≠ 0) (hbd : det B D ≠ 0)
    (hb : B.1 ≠ 0) : Similar P Q := by
  let a := (Q 1).1 - (Q 0).1
  let b := (P 1).1 - (P 0).1
  have z : (remPt P Q a b 0).1 = 0 ∧ (remPt P Q a b 0).2 = 0 := by simp [remPt]
  obtain ⟨p1,p2,p3,p4,p5⟩ := hp
  obtain ⟨q1,q2,q3,q4,q5⟩ := hq
  have one := intersection B (0,1) _ (by simpa [det] using hb)
    (move_rem P Q a b 1 0 B p1 q1 z) (by simp [det,remPt,a,b,Int.mul_comm])
  have two := intersection A C _ hac (move_rem P Q a b 2 1 A p2 q2 one)
    (move_rem P Q a b 2 0 C p4 q4 z)
  have three := intersection B D _ hbd (move_rem P Q a b 3 2 B p3 q3 two)
    (move_rem P Q a b 3 0 D p5 q5 z)
  refine ⟨a,b,a*(P 0).1 - b*(Q 0).1,a*(P 0).2 - b*(Q 0).2,
          by unfold a; omega,?_⟩
  intro i
  have hi : (remPt P Q a b i).1 = 0 ∧ (remPt P Q a b i).2 = 0 := by
    have e : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases e i with rfl|rfl|rfl|rfl
    · exact z
    · exact one
    · exact two
    · exact three
  simp only [remPt] at hi
  grind

theorem twist_cover {P : Placement 4} (h : Twisted P) :
    ∃ B, SpanLE B 7 ∧ Similar P B := by
  obtain ⟨a,b,c,d,ho,hp⟩ := h
  obtain ⟨h1,hac,hbd,hb,hq,hw⟩ := shape_table a b c d ho
  exact ⟨_,hw,twist_similar _ _ _ _ _ _ hp hq h1 hac hbd hb⟩

end RiderVertices


/-!
Repeated bisection for the vertical and two diagonal directions.
The labels are permuted for induction. Label 0 is the origin. Labels 1
through r are the raised points (1,1), (2,2), ... in increasing order.
The remaining labels are the bottom points (2^r,0), (2^(r-1),0), ...
ending at (2,0), or also (1,0) in the even case.
-/

namespace RiderVertices

open Lean.Grind

variable {q r : Nat}

def halving (r q : Nat) : Placement q := fun i =>
  if i.val = 0 then (0,0)
  else if i.val ≤ r then ((2:Int)^(i.val-1), (2:Int)^(i.val-1))
  else ((2:Int)^(2*r+1-i.val), 0)

private theorem pow2pos (k : Nat) : 0 < (2:Int)^k := Int.pow_pos (by decide)

private theorem pow2le {i j : Nat} (h : i ≤ j) : (2:Int)^i ≤ (2:Int)^j := by
  by_cases e : i = j
  · rw [e]; exact Int.le_refl _
  · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) (by omega))

private theorem pow2inj {i j : Nat} (h : (2:Int)^i = (2:Int)^j) : i = j := by
  by_cases e : i < j
  · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) e
    omega
  by_cases f : j < i
  · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) f
    omega
  omega

private theorem halving_inside (i : Fin q) :
    0 ≤ (halving r q i).1 ∧ (halving r q i).1 ≤ (2:Int)^r ∧
    0 ≤ (halving r q i).2 ∧ (halving r q i).2 ≤ (2:Int)^r := by
  have hp := pow2pos r
  unfold halving
  split
  · dsimp; omega
  split
  · dsimp
    have := pow2pos (i.val-1)
    have := pow2le (i := i.val-1) (j := r) (by omega)
    omega
  · dsimp
    have := pow2pos (2*r+1-i.val)
    have := pow2le (i := 2*r+1-i.val) (j := r) (by omega)
    omega

private theorem halving_distinct (hq : q ≤ 2*r+2) (i j : Fin q)
    (e : halving r q i = halving r q j) : i = j := by
  apply Fin.ext
  have hi := pow2pos (i.val-1)
  have hj := pow2pos (j.val-1)
  have hbi := pow2pos (2*r+1-i.val)
  have hbj := pow2pos (2*r+1-j.val)
  unfold halving at e
  all_goals repeat' split at e
  all_goals
    simp only [Prod.mk.injEq] at e
    first | omega | (have := pow2inj e.1; omega)

private theorem has_zero (hq : 2*r+1 ≤ q) :
    ∃ i, halving r q i = (0,0) := by
  exact ⟨⟨0, by omega⟩, by simp [halving]⟩

private theorem has_raised (hq : 2*r+1 ≤ q) (k : Nat) (hk : k < r) :
    ∃ i, halving r q i = ((2:Int)^k, (2:Int)^k) := by
  refine ⟨⟨k+1, by omega⟩, ?_⟩
  have hk' : k+1 ≤ r := hk
  simp [halving, hk']

private theorem has_bottom (hq : 2*r+1 ≤ q) (k : Nat) (hk : k < r) :
    ∃ i, halving r q i = ((2:Int)^(k+1), 0) := by
  refine ⟨⟨2*r-k, by omega⟩, ?_⟩
  have hn : 2*r-k ≠ 0 := by omega
  have hb : ¬2*r-k ≤ r := by omega
  have he : 2*r+1-(2*r-k) = k+1 := by omega
  simp [halving, hn, hb, he]

section Lines
variable {P : Placement q} {d : Int} {A : Type} [IntModule A]
  {u : A} {X : Fin q → A × A}

private theorem vert (h : Active trident P d u X) (i j : Fin q)
    (he : (P i).1 = (P j).1) : (X i).1 = (X j).1 := by
  by_cases e : i = j
  · rw [e]
  have h' := h.attack (0,1) (by decide) i j e (by
    change 1 * (P i).1 - 0 * (P i).2 = 1 * (P j).1 - 0 * (P j).2
    omega)
  simp only [line] at h'
  grind

private theorem diag (h : Active trident P d u X) (i j : Fin q)
    (he : (P i).1 - (P i).2 = (P j).1 - (P j).2) :
    (X i).1 - (X i).2 = (X j).1 - (X j).2 := by
  by_cases e : i = j
  · rw [e]
  have h' := h.attack (1,1) (by decide) i j e (by
    change 1 * (P i).1 - 1 * (P i).2 = 1 * (P j).1 - 1 * (P j).2
    omega)
  simp only [line] at h'
  grind

private theorem anti (h : Active trident P d u X) (i j : Fin q)
    (he : (P i).1 + (P i).2 = (P j).1 + (P j).2) :
    (X i).1 + (X i).2 = (X j).1 + (X j).2 := by
  by_cases e : i = j
  · rw [e]
  have h' := h.attack (-1,1) (by decide) i j e (by
    change 1 * (P i).1 - (-1) * (P i).2 = 1 * (P j).1 - (-1) * (P j).2
    omega)
  simp only [line] at h'
  grind

private theorem half_step [NoNatZeroDivisors A] (h : Active trident P d u X)
    (z i j : Fin q) (k : Nat) (hz : P z = (0,0))
    (hi : P i = ((2:Int)^k, (2:Int)^k)) (hj : P j = ((2:Int)^(k+1),0))
    (hs : d • (X j).1 = (2:Int)^(k+1) • u) :
    d • (X i).1 = (2:Int)^k • u ∧ d • (X i).2 = (2:Int)^k • u := by
  have hz1 := h.left z (by rw [hz])
  have hz2 := h.bottom z (by rw [hz])
  have hj2 := h.bottom j (by rw [hj])
  have eq := diag h i z (by simp [hi, hz])
  have same : (X i).1 = (X i).2 := by grind
  have p : (2:Int)^(k+1) = (2:Int)^k + (2:Int)^k := by
    rw [Int.pow_succ]; omega
  have add := anti h i j (by simp [hi, hj, p])
  have ha := congrArg (fun a : A => d • a) add
  rw [IntModule.zsmul_add, hj2, AddCommMonoid.add_zero, hs, p, IntModule.add_zsmul, same] at ha
  rw [same]
  grind

end Lines

private theorem halving_isolated (hq : 2*r+1 ≤ q) :
    Isolated trident (halving r q) ((2:Int)^r) := by
  intro A inst cancel u X h
  obtain ⟨z, hz⟩ := has_zero hq
  -- Descend from the right boundary. At exponent k the raised point
  -- is forced by the preceding bottom point and the origin. A vertical
  -- attack then forces the corresponding bottom abscissa.
  have descend : ∀ n k : Nat, k+n = r → ∀ i, halving r q i = ((2:Int)^k,0) →
      (2:Int)^r • (X i).1 = (2:Int)^k • u := by
    intro n
    induction n with
    | zero =>
      intro k he i hi
      have ek : k = r := by omega
      subst k
      rw [h.right i (by rw [hi])]
    | succ n ih =>
      intro k he i hi
      have hk : k < r := by omega
      obtain ⟨a, ha⟩ := has_raised hq k hk
      obtain ⟨b, hb⟩ := has_bottom hq k hk
      have prev := ih (k+1) (by omega) b hb
      have next := half_step h z a b k hz ha hb prev
      rw [vert h i a (by rw [hi, ha])]
      exact next.1
  intro i
  by_cases zero : i.val = 0
  · have hi : halving r q i = (0,0) := by simp [halving, zero]
    rw [hi, h.left i (by rw [hi]), h.bottom i (by rw [hi])]
    simp only [IntModule.zsmul_zero, IntModule.zero_zsmul, and_self]
  by_cases raised : i.val ≤ r
  · let k := i.val - 1
    have hk : k < r := by dsimp [k]; omega
    have hi : halving r q i = ((2:Int)^k, (2:Int)^k) := by
      simp only [halving, if_neg zero, if_pos raised, k]
    obtain ⟨b, hb⟩ := has_bottom hq k hk
    have prev := descend (r-(k+1)) (k+1) (by omega) b hb
    rw [hi]
    exact half_step h z i b k hz hi hb prev
  · let k := 2*r+1-i.val
    have hk : k ≤ r := by dsimp [k]; omega
    have hi : halving r q i = ((2:Int)^k,0) := by
      simp only [halving, if_neg zero, if_neg raised, k]
    rw [hi]
    refine ⟨descend (r-k) k (by omega) i hi, ?_⟩
    rw [h.bottom i (by rw [hi])]
    simp only [IntModule.zsmul_zero, IntModule.zero_zsmul]

/-- Both parities. The optional last bottom point uses a vertical line
and the bottom boundary, so it leaves the exact denominator unchanged. -/
theorem halving_vertex (hr : 1 ≤ r) (lo : 2*r+1 ≤ q) (hi : q ≤ 2*r+2) :
    IsVertex trident (halving r q) ((2:Int)^r) where
  positive := pow2pos r
  inside := halving_inside
  distinct := halving_distinct hi
  denominator m := by
    constructor
    · intro hm
      obtain ⟨i, he⟩ := has_raised lo 0 hr
      have hm' := (hm i).1
      simpa only [he, Int.pow_zero, Int.mul_one] using hm'
    · intro hm i
      exact ⟨Int.dvd_mul_of_dvd_left hm, Int.dvd_mul_of_dvd_left hm⟩
  isolated := halving_isolated lo

theorem halving_odd (r : Nat) (hr : 1 ≤ r) :
    IsVertex trident (halving r (2*r+1)) ((2:Int)^r) :=
  halving_vertex hr (by omega) (by omega)

theorem halving_even (r : Nat) (hr : 1 ≤ r) :
    IsVertex trident (halving r (2*r+2)) ((2:Int)^r) :=
  halving_vertex hr (by omega) (by omega)

end RiderVertices


namespace RiderVertices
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

/-- From uniqueness and the exact denominator over an ordered field to Candidate. -/
theorem candidate_of_unit (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (hd : 0 < d)
    (hu : ∀ X : Fin q → K × K, Active M (normalize K P d) 1 1 X → X = normalize K P d)
    (he : ∀ m : Int, (∀ i,
       (∃ a : Int, (m : K) * (normalize K P d i).1 = (a : K)) ∧
       (∃ b : Int, (m : K) * (normalize K P d i).2 = (b : K))) ↔ d ∣ m) :
    Candidate M P d := by
  refine ⟨hd,intRigid_of_unit hd hu,?_⟩
  intro m
  rw [← he m]
  unfold Clears normalize
  simp only [integral_iff hd]
end

theorem golden_bound {M : List Point} {P : Placement q} {d L : Int}
    {A : Fin 3 → Point} (h : Candidate M P d) (hg : Golden A P) (hl : 1 ≤ L)
    (hs : ∀ j k : Fin 3, j ≠ k → SpanLE (image q A j k) L) : d ≤ L := by
  obtain ⟨j,k,hjk,hsim⟩ := hg
  exact span_bound h.1 h.2.1 h.2.2 hl (hs j k hjk) hsim

theorem trident_gap :
    IsVertex trident trident7 8 ∧ (fib 5 : Int) - 1 = 7 ∧
    ∀ (P : Placement 7) d, Candidate trident P d → Golden T P → d ≤ 7 ∧ d < 8 := by
  refine ⟨trident7_vertex,by decide,?_⟩
  intro P d h g
  have b := golden_bound h g (by decide : (1:Int) ≤ 7) trident_spans
  exact ⟨b,by omega⟩

theorem semiqueen_gap :
    IsVertex semiqueen semiqueen10 9 ∧ fib 5 = 8 ∧
    ∀ (P : Placement 10) d, Candidate semiqueen P d → Golden S P → d ≤ 8 ∧ d < 9 := by
  refine ⟨semiqueen10_vertex,by decide,?_⟩
  intro P d h g
  have b := golden_bound h g (by decide : (1:Int) ≤ 8) semi_spans
  exact ⟨b,by omega⟩

theorem semiqueen12_gap :
    IsVertex semiqueen semiqueen12 14 ∧ fib 6 = 13 ∧
    ∀ (P : Placement 12) d, Candidate semiqueen P d → Golden S P → d ≤ 13 ∧ d < 14 := by
  refine ⟨semiqueen12_vertex,by decide,?_⟩
  intro P d h g
  have b := golden_bound h g (by decide : (1:Int) ≤ 13) semi12_spans
  exact ⟨b,by omega⟩

theorem rider_gap :
    IsVertex rider rider4 8 ∧
    ∀ (P : Placement 4) d, Candidate rider P d → Twisted P → d ≤ 7 ∧ d < 8 := by
  refine ⟨rider4_vertex,?_⟩
  intro P d h g
  obtain ⟨B,hB,hs⟩ := twist_cover g
  have b := span_bound h.1 h.2.1 h.2.2 (by decide : (1:Int) ≤ 7) hB hs
  exact ⟨b,by omega⟩

theorem fib_power (r : Nat) (hr : 3 ≤ r) : (fib (r+2) : Int) ≤ (2:Int)^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => decide
  | succ k ih =>
    let r := 3+k
    change (fib (r+3) : Int) ≤ (2:Int)^(r+1)
    change (fib (r+2) : Int) ≤ (2:Int)^r at ih
    have mono : fib (r+1) ≤ fib (r+2) := by rw [fib]; omega
    rw [Int.pow_succ, fib, show r+1+1 = r+2 by omega]
    omega

theorem odd_counterexamples (r : Nat) (hr : 3 ≤ r) :
    IsVertex trident (halving r (2*r+1)) ((2:Int)^r) ∧
    (fib (r+2) : Int) - 1 < (2:Int)^r := by
  have b := fib_power r hr
  exact ⟨halving_odd r (by omega),by omega⟩

theorem even_counterexamples (r : Nat) (hr : 4 ≤ r) :
    IsVertex trident (halving r (2*r+2)) ((2:Int)^r) ∧
    2*(fib (r+1) : Int) - 1 < (2:Int)^r := by
  have b := fib_power (r-1) (by omega)
  rw [show r-1+2 = r+1 by omega] at b
  refine ⟨halving_even r (by omega),?_⟩
  rw [show (2:Int)^r = 2^(r-1)*2 by rw [← Int.pow_succ, show (r-1).succ = r by omega]]
  omega
end RiderVertices
