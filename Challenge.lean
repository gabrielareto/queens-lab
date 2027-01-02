module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Group.Finsupp

@[expose] public section

/-!
# Sparse signed counts for queens on a board with forbidden cells

All coordinates are zero-based. The proof counts unordered sets of legal cells
of size k. Symmetric images remain distinct. All signs and table values are exact
integers. A mask records selected diagonals, not the set of occupied diagonals.

The independent statements in this file share their definitions with the
original formal development by transcription. This file imports only Mathlib.
The nine theorem holes appear at the end. See the accompanying note for the
role of each hypothesis and the scope of the read bound.
-/

namespace DP622.Cells
open Finset
open scoped Classical
variable {n : ℕ}
/-- A cell as a pair of finite row and column indices. -/
abbrev Cell (n : ℕ) := Fin n × Fin n
/-- Every chosen cell is allowed by U. Distinct cells share no row, column or diagonal. -/
def good (U : ℤ → Fin n → Prop) (S : Finset (Cell n)) : Prop :=
  (∀ p ∈ S, U p.1.val p.2) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    ((p.1.val : ℤ) - q.1.val).natAbs ≠ ((p.2.val : ℤ) - q.2.val).natAbs
/-- All legal k-element cell sets. Forbidden cells never block attacks. -/
noncomputable def placements (U : ℤ → Fin n → Prop) (k : ℕ) :
    Finset (Finset (Cell n)) :=
  (powersetCard k (univ ×ˢ univ)).filter (good U)
end DP622.Cells

namespace DP622.Support
open Finset
open scoped Classical
/-- A slope and its invariant integer label. True uses column minus row. -/
abbrev Diag := Bool × ℤ
/-- A finite set of diagonal labels. -/
abbrev Mask := Finset Diag
/-- A column choice or a skip at each of A rows. -/
abbrev Rows (n A : ℕ) := Fin A → Option (Fin n)
/-- Physical row after p steps from the top or bottom, extended to integer rows. -/
def physical (n : ℕ) (top : Bool) (p : ℕ) : ℤ :=
  if top then p else (n : ℤ) - 1 - p
/-- The two diagonal labels of a cell. -/
def through (r : ℤ) (c : ℕ) : Mask :=
  {(true, (c : ℤ) - r), (false, (c : ℤ) + r)}
/-- Column at which the diagonal meets a specified integer row. -/
def col (r : ℤ) (d : Diag) : ℤ :=
  if d.1 then d.2 + r else d.2 - r
/-- Diagonals meeting the n columns of a given row. -/
def line (n : ℕ) (r : ℤ) : Mask := (range n).biUnion (through r)
/-- Labels visible from the next row in sweep order. -/
def live (n : ℕ) (top : Bool) (p : ℕ) := line n (physical n top p)
/-- Labels at the chosen cell in row p, or the empty set on skips or out of range. -/
def hits {n A : ℕ} (top : Bool) (P : Rows n A) (p : ℕ) : Mask :=
  if hp : p < A then
    match P ⟨p,hp⟩ with
    | none => ∅
    | some c => through (physical n top p) c.val
  else ∅
/-- Parity sign of a finite set. -/
def sign {α : Type} (J : Finset α) : ℤ := (-1) ^ J.card
/-- Reconstruct a predecessor by replacing the incident part with J. -/
def prior (X M J : Mask) : Mask := (M \ X) ∪ J
/-- Labels visible on both sides of the cut. -/
def center (n a b : ℕ) : Mask := live n true a ∩ live n false b
/-- Oriented column, reflected exactly when the diagonal moves left along the sweep. -/
def index (n : ℕ) (top : Bool) (p : ℕ) (d : Diag) : ℤ :=
  let c := col (physical n top p) d
  if d.1 = top then c else (n : ℤ) - 1 - c
/-- Columns used by the assignment. -/
noncomputable def columns {n A : ℕ} (P : Rows n A) : Finset (Fin n) :=
  univ.filter fun c => ∃ i, P i = some c
/-- No column occurs twice. -/
def Rooks {n A : ℕ} (P : Rows n A) : Prop :=
  ∀ i j c, P i = some c → P j = some c → i = j
/-- Every occupied cell is allowed. -/
def Allowed {n A : ℕ} (U : ℤ → Fin n → Prop) (top : Bool) (P : Rows n A) : Prop :=
  ∀ i c, P i = some c → U (physical n top i.val) c
/-- Allowed assignments with no repeated columns. Diagonal conflicts are still possible. -/
noncomputable def placements {n : ℕ} (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) :
    Finset (Rows n A) := univ.filter (fun P => Allowed U top P ∧ Rooks P)
/-- Disjoint sets of columns with total cardinality k. -/
def Compatible {n : ℕ} (k : ℕ) (C D : Finset (Fin n)) : Prop :=
  Disjoint C D ∧ C.card + D.card = k
end DP622.Support

namespace DP622.Join
open Finset
open scoped Classical
open DP622.Support
variable {n : ℕ}
/-- A set of occupied columns. -/
abbrev Col (n : ℕ) := Finset (Fin n)
/-- A signed coefficient for each set of columns. -/
abbrev Table (n : ℕ) := Col n → ℤ
/-- Sum of products over all compatible pairs of column sets. -/
noncomputable def pair (k : ℕ) (F G : Table n) : ℤ :=
  ∑ C, ∑ D, if Compatible k C D then F C * G D else 0
/-- Diagonal label under reversal of the physical row order. -/
def mirror (n : ℕ) (d : Diag) : Diag :=
  if d.1 then (false, d.2 + n - 1) else (true, d.2 - n + 1)
/-- Apply physical row reflection to the whole mask. -/
def mirrorMask (n : ℕ) (M : Mask) : Mask := M.image (mirror n)
end DP622.Join

namespace DP622.Heritage
open Finset
noncomputable section
/-- Mark, column, row and offset costs on the discrete grid. -/
structure Costs where
  w : ℕ → ℝ
  h : ℕ → ℝ
  g : ℕ → ℝ
  e : ℕ → ℝ
/-- Sample at integer grid points for marks and at midpoints for the other costs. -/
def sample (n : ℕ) (w h g e : ℝ → ℝ) : Costs where
  w i := w (i / (n : ℝ))
  h c := h (((c : ℝ) + 1/2) / n)
  g j := g (((j : ℝ) + 1/2) / n)
  e j := e (((j : ℝ) + 1/2) / n)
/-- Two sets of oriented mark positions and the cost of the occupied columns. -/
structure Key where
  L : Finset ℕ
  R : Finset ℕ
  t : ℝ
/-- Increase each oriented position by one. -/
def advance (B : Finset ℕ) : Finset ℕ := B.image Nat.succ
/-- Sum over the first b indices starting at zero. -/
def total (f : ℕ → ℝ) (b : ℕ) := ∑ i ∈ range b, f i
/-- Cost of the marks of one slope at displacement j. -/
def bill (n j : ℕ) (w : ℕ → ℝ) (B : Finset ℕ) := ∑ i ∈ B, w (n-i+j)
/-- Combined cost of both slopes at displacement j. -/
def charge (n j : ℕ) (w : ℕ → ℝ) (k : Key) :=
  bill n j w k.L + bill n j w k.R
/-- Allowance determined by height A, progress p, shift j, diagonal reserve D and cost t. -/
def budget (n A p j : ℕ) (W : Costs) (D t : ℝ) :=
  total W.h n - t + total W.g (n-p+j) - total W.g j + D +
    total W.e (A-p+j) - total W.e j
/-- Every shifted cost through shift p fits its allowance. -/
def S (n A p : ℕ) (W : Costs) (D : ℝ) (k : Key) : Prop :=
  ∀ j ≤ p, charge n j W.w k ≤ budget n A p j W D k.t
/-- The current marks fit the allowance from the processed rows. -/
def P (p : ℕ) (W : Costs) (D : ℝ) (k : Key) : Prop :=
  (∑ i ∈ k.L, W.w i) + (∑ i ∈ k.R, W.w i) ≤ k.t + total W.g p + D
/-- Assign each mark a distinct delay and a distinct free column within the remaining rows. -/
def Fits (n p : ℕ) (C B : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ B, f i < n-p ∧ i + f i < n ∧ i + f i ∉ C) ∧
    Set.InjOn f ↑B ∧ Set.InjOn (fun i => i + f i) ↑B
/-- Reflect column indices across the middle of the board. -/
def reflect (n : ℕ) (C : Finset ℕ) := C.image (fun i => n-1-i)
/-- Shifted inequalities and a separate feasible schedule for each slope. -/
def Domain (n A p : ℕ) (W : Costs) (D : ℝ) (C : Finset ℕ) (k : Key) : Prop :=
  S n A p W D k ∧ Fits n p C k.L ∧ Fits n p (reflect n C) k.R
/-- Diagonal cost indices from one through twice the side minus one. -/
def labels (n : ℕ) := (range (2*n)).erase 0
/-- Total diagonal reserve for both slopes. -/
def diagBudget (n : ℕ) (a : ℕ → ℝ) := 2 * ∑ i ∈ labels n, a i
end
end DP622.Heritage

namespace DP622.Support
open Finset
open scoped Classical
/-- A test at one prefix and mask, parameterized by the full sweep height. -/
abbrev Guard (n : ℕ) := ∀ {A : ℕ}, Bool → Rows n A → ℕ → Mask → Prop
/-- Signed coefficient for a fixed assignment. Test both guards even at the initial row. -/
noncomputable def guardedSweep {n A : ℕ} (D B : Guard n) (top : Bool) (P : Rows n A) :
    ℕ → Mask → ℤ
  | 0, M => if D top P 0 M ∧ B top P 0 M ∧ M = ∅ then 1 else 0
  | p+1, M =>
      if D top P (p+1) M ∧ B top P (p+1) M ∧ M ⊆ live n top (p+1) then
        ∑ J ∈ (hits top P p).powerset, sign J *
          guardedSweep D B top P p (prior (hits top P p) M J)
      else 0
end DP622.Support

namespace DP622.Heritage
open Finset
noncomputable section
variable {n p A : ℕ}
/-- Split physical labels by motion and store oriented positions and column cost. -/
def toKey (n : ℕ) (top : Bool) (p : ℕ) (M : Support.Mask) (t : ℝ) : Key where
  L := (M.filter fun d => d.1 = top).image (fun d => (Support.index n top p d).toNat)
  R := (M.filter fun d => d.1 ≠ top).image (fun d => (Support.index n top p d).toNat)
  t := t
/-- Occupied columns as natural numbers. -/
def used (P : Support.Rows n p) := (Support.columns P).image Fin.val
/-- First p local rows, padded with skips when necessary. -/
def pref (P : Support.Rows n A) (p : ℕ) : Support.Rows n p :=
  fun i => if h : i.val < A then P ⟨i.val,h⟩ else none
end
end DP622.Heritage

namespace DP622.Calendar
open Finset DP622.Heritage
/-- In each of the remaining rows, either advance every mark or close one in a free column first. -/
def feasible (n : ℕ) : ℕ → Finset ℕ → Finset ℕ → Prop
  | 0, _, B => B = ∅
  | d+1, C, B => feasible n d C (advance B) ∨ ∃ i ∈ B, i < n ∧ i ∉ C ∧
        feasible n d (insert i C) (advance (B.erase i))
end DP622.Calendar

namespace DP622.Movement
open Finset Support Heritage
open scoped Classical
noncomputable section
/-- True side selects labels whose columns increase along the sweep. -/
def dir (top l : Bool) (d : Diag) : Prop := if l then d.1 = top else d.1 ≠ top
/-- Oriented positions for one direction of motion. -/
def side (n : ℕ) (top : Bool) (p : ℕ) (l : Bool) (M : Mask) :=
  (M.filter (dir top l)).image fun d => (index n top p d).toNat
end
end DP622.Movement

namespace DP622.Weights
open DP622.Heritage
noncomputable section
/-- Common positive multiplier. -/
def α : ℝ := 1548 / 1000
/-- Center for the mark and diagonal weights. -/
def b : ℝ := 1023 / 1000
/-- Column threshold parameter. -/
def u : ℝ := 5775 / 100000
/-- Row threshold parameter. -/
def v : ℝ := 807 / 10000
/-- Sum of the two squared threshold parameters. -/
def z : ℝ := u^2 + v^2
/-- Cost per oriented mark. -/
def w (s : ℝ) := α * max 0 ((max 0 (b-s))^2 - z)
/-- Reserve for one diagonal label. -/
def diag (s : ℝ) := α * max 0 (z - (s-b)^2)
/-- Cost per occupied column. -/
def h (x : ℝ) := 2 * α * max 0 ((x-1/2)^2 - u^2)
/-- Row contribution. -/
def g (y : ℝ) := 2 * α * max 0 ((max 0 (b-1/2-y))^2 - v^2)
/-- Offset contribution. -/
def e (y : ℝ) := α * (z - (b-1)^2 + 2*(b-1)*y)
/-- Grid of the fixed costs for side n. -/
def W (n : ℕ) : Costs := sample n w h g e
/-- Diagonal reserve sampled at the grid points. -/
def a (n : ℕ) : ℕ → ℝ := fun i => diag (i / (n : ℝ))
end
end DP622.Weights

namespace DP622.Composed
open Finset Support Heritage Movement
open scoped Classical
noncomputable section
variable {n A : ℕ}
/-- Mark positions and column cost of the first p rows. -/
def state (W : Costs) (top : Bool) (R : Rows n A) (p : ℕ) (M : Mask) :=
  toKey n top p M (∑ i ∈ used (pref R p), W.h i)
/-- Require the future constraints for a fixed row assignment. -/
def domain (n : ℕ) (W : Costs) (a : ℕ → ℝ) : Guard n :=
  fun {A} top R p M => Domain n A p W (diagBudget n a) (used (pref R p)) (state W top R p M)
/-- Require the current mark costs to be covered. -/
def paid (n : ℕ) (W : Costs) (a : ℕ → ℝ) : Guard n :=
  fun top R p M => Heritage.P p W (diagBudget n a) (state W top R p M)
end
end DP622.Composed

namespace DP622.Fast
open Finset Support Movement Join
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- An allowed cell stays allowed exactly under physical row reflection. -/
def SymmetricRows (U : ℤ → Fin n → Prop) : Prop :=
  ∀ i : Fin n, ∀ c, U i.val c ↔ U ((n : ℤ) - 1 - i.val) c
/-- Future test with the fixed grid of weights. -/
abbrev dom (n : ℕ) : Guard n := Composed.domain n (Weights.W n) (Weights.a n)
/-- Current cost test with the fixed grid of weights. -/
abbrev budget (n : ℕ) : Guard n := Composed.paid n (Weights.W n) (Weights.a n)
end
end DP622.Fast

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- Allowed rook assignments of height A with every row at or after p empty. -/
def prefixes (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : Finset (Rows n A) :=
  (placements A U top).filter fun R => ∀ j : Fin A, p ≤ j.val → R j = none
/-- A skip is always legal. A placement must be allowed and use a fresh column. -/
def eligible (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) (C : Col n)
    (o : Option (Fin n)) : Prop :=
  match o with
  | none => True
  | some c => U (physical n top p) c ∧ c ∉ C
/-- Record the new column or leave the set unchanged on a skip. -/
def addCol (C : Col n) (o : Option (Fin n)) : Col n :=
  match o with
  | none => C
  | some c => insert c C
/-- The two labels of a placement, or no labels for a skip. -/
def incident (n : ℕ) (top : Bool) (p : ℕ) (o : Option (Fin n)) : Mask :=
  match o with
  | none => ∅
  | some c => through (physical n top p) c.val
end
end DP622.Grouped

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- Finitely supported signed table keyed by a column set and a mask. -/
abbrev Sparse (n : ℕ) := (Col n × Mask) →₀ ℤ
/-- Add emissions by key. A zero total disappears from the support. -/
def collect (es : List ((Col n × Mask) × ℤ)) : Sparse n :=
  (es.map fun e => Finsupp.single e.1 e.2).sum
/-- Apply the emission rule to every supported key and accumulate weighted outputs. -/
def distribute (T : Sparse n) (emit : Col n × Mask → List ((Col n × Mask) × ℤ)) :
    Sparse n :=
  collect (T.support.toList.flatMap fun x => (emit x).map fun e => (e.1,e.2 * T x))
end
end DP622.Grouped

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- Both cost and scheduling tests together with visibility of the mask. -/
def keep (A p : ℕ) (top : Bool) (C : Col n) (M : Mask) : Prop :=
  let W := Weights.W n
  let D := Heritage.diagBudget n (Weights.a n)
  let cols := C.image Fin.val
  let K := Heritage.toKey n top p M (∑ i ∈ cols, W.h i)
  Heritage.Domain n A p W D cols K ∧ Heritage.P p W D K ∧ M ⊆ live n top p
/-- Reference sum of guarded coefficients over all prefixes with the given column set. -/
def byRows (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (C : Col n) (M : Mask) : ℤ :=
  ∑ R ∈ prefixes A p U top with columns R = C,
    guardedSweep (Fast.dom n) (Fast.budget n) top R p M
/-- Replace incident marks by each possible subset. The old incident marks determine the sign. -/
def emit (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool)
    (x : Col n × Mask) : List ((Col n × Mask) × ℤ) :=
  (univ : Finset (Option (Fin n))).toList.flatMap fun o =>
    let X := incident n top p o
    let V := addCol x.1 o
    (X.powerset.filter fun O => eligible U top p x.1 o ∧
        keep A (p+1) top V ((x.2 \ X) ∪ O)).toList.map fun O =>
      ((V,(x.2 \ X) ∪ O),sign (x.2 ∩ X))
/-- Sparse recurrence starting at the empty key with coefficient one. -/
def run (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : ℕ → Sparse n
  | 0 => Finsupp.single (∅,∅) 1
  | p+1 => distribute (run A U top p) (emit A p U top)
/-- Table of column coefficients at a fixed mask. -/
def atMask (T : Sparse n) (M : Mask) : Table n := fun C => T (C,M)
/-- All column sets with a nonzero coefficient at mask I. -/
def bucket (T : Sparse n) (I : Mask) : Finset (Col n) :=
  (T.support.filter fun x => x.2 = I).image Prod.fst
/-- Given a target mask, sum incoming terms from predecessor buckets using test K. -/
def query (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ)
    (K : Col n → Mask → Prop) (T : Sparse n) (M : Mask) : Table n := fun D =>
  ∑ o : Option (Fin n), ∑ J ∈ (incident n top p o).powerset,
    let I := prior (incident n top p o) M J
    ∑ C ∈ bucket T I, if eligible U top p C o ∧ addCol C o = D ∧ K D M then
      sign J * T (C,I) else 0
/-- Process the extra bottom row with only the visibility test on the destination mask. -/
def finalGroup (a : ℕ) (U : ℤ → Fin n → Prop) (T : Sparse n) (M : Mask) : Table n :=
  query U false a (fun _ N => N ⊆ live n false (a+1)) T M
/-- Projection of the nonzero support onto masks. -/
def masks (T : Sparse n) : Finset Mask := T.support.image Prod.snd
end
end DP622.Grouped

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- Possible target masks from supported masks, allowed row choices and visibility. -/
def candidates (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) (T : Sparse n) : Finset Mask :=
  (masks T).biUnion fun I =>
    (univ.filter fun o => eligible U top p ∅ o).biUnion fun o =>
      let X := incident n top p o
      (X.powerset.image fun O => (I \ X) ∪ O).filter fun M => M ⊆ live n top (p+1)
end
end DP622.Grouped

namespace DP622.Scaled
/-- Squared threshold sum with denominator cleared. -/
def z : ℤ := 1155^2 + 1614^2
/-- Integer mark cost. -/
def w (n i : ℕ) : ℤ :=
  max 0 ((max 0 (20460 * (n : ℤ) - 20000 * (i : ℤ)))^2 - z * (n : ℤ)^2)
/-- Integer column cost. -/
def h (n i : ℕ) : ℤ :=
  2 * max 0 ((20000 * (i : ℤ) + 10000 - 10000 * (n : ℤ))^2 - (1155 * (n : ℤ))^2)
/-- Integer row cost. -/
def g (n i : ℕ) : ℤ :=
  2 * max 0 ((max 0 (10460 * (n : ℤ) - 20000 * ((i : ℤ)+1) + 10000))^2 -
    (1614 * (n : ℤ))^2)
/-- Integer reserve for one diagonal. -/
def diag (n i : ℕ) : ℤ :=
  max 0 (z * (n : ℤ)^2 - (20000 * (i : ℤ) - 20460 * (n : ℤ))^2)
/-- Cumulative integer offset for the first j terms. -/
def E (n j : ℕ) : ℤ :=
  (z - 460^2) * (n : ℤ)^2 * j + 460 * 20000 * (n : ℤ) * (j : ℤ)^2
end DP622.Scaled

namespace DP622.Scaled
open Finset Support Heritage Join Movement Grouped
open scoped Classical
noncomputable section
variable {n : ℕ}
/-- Sum of integer column costs. -/
def cols (n : ℕ) (C : Finset ℕ) : ℤ := ∑ i ∈ C, h n i
/-- Cumulative integer row cost. -/
def G (n p : ℕ) : ℤ := ∑ i ∈ range p, g n i
/-- Integer diagonal reserve for both slopes. -/
def D (n : ℕ) : ℤ := 2 * ∑ i ∈ labels n, diag n i
/-- Accumulated cost for one set of marks. -/
def past (n : ℕ) (L : Finset ℕ) : ℤ := ∑ i ∈ L, w n i
/-- Shifted cost for one set of marks. -/
def future (n j : ℕ) (L : Finset ℕ) : ℤ := ∑ i ∈ L, w n (n-i+j)
/-- Shifted bounds, one recursive schedule per slope and the current cost bound. -/
def condition (n A p : ℕ) (C L R : Finset ℕ) : Prop :=
  (∀ j ≤ p, future n j L + future n j R ≤
    cols n (range n) - cols n C + D n + G n (n-p+j) - G n j + E n (A-p+j) - E n j) ∧
  Calendar.feasible n (n-p) C L ∧ Calendar.feasible n (n-p) (reflect n C) R ∧
  past n L + past n R ≤ cols n C + G n p + D n
/-- Apply the integer tests at the oriented positions associated to the physical mask. -/
def allowedZ (A p : ℕ) (top : Bool) (C : Col n) (M : Mask) : Prop :=
  condition n A p (C.image Fin.val) (side n top p true M) (side n top p false M)
/-- Emission with integer tests and visibility on the destination. -/
def emitZ (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool)
    (x : Col n × Mask) : List ((Col n × Mask) × ℤ) :=
  (univ : Finset (Option (Fin n))).toList.flatMap fun o =>
    let X := incident n top p o
    let V := addCol x.1 o
    (X.powerset.filter fun O => eligible U top p x.1 o ∧
        allowedZ A (p+1) top V ((x.2 \ X) ∪ O) ∧ ((x.2 \ X) ∪ O) ⊆ live n top (p+1)).toList.map
      fun O => ((V,(x.2 \ X) ∪ O),sign (x.2 ∩ X))
/-- Signed sparse recurrence using integer costs and recursive schedules. -/
def runZ (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : ℕ → Sparse n
  | 0 => Finsupp.single (∅,∅) 1
  | p+1 => distribute (runZ A U top p) (emitZ A p U top)
/-- Read the reflected mask and impose the shorter cost and scheduling tests. -/
def viewZ (a : ℕ) (T : Sparse n) (M : Mask) : Table n :=
  fun C => if allowedZ a a false C (mirrorMask n M)
    then T (C,mirrorMask n M) else 0
end
end DP622.Scaled

/-! ## Claims -/

namespace DP622.Scaled
open Finset Support Heritage Join Movement Grouped
open scoped Classical
variable {n a b p A : ℕ}

/-- For positive side and either balanced cut the signed join counts exactly all legal k-sets. -/
theorem countZ (k : ℕ) (U : ℤ → Fin n → Prop) (hn : 0 < n)
    (cut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (atMask (runZ a U true a) M) (atMask (runZ b U false b) M)) =
      ((Cells.placements U k).card : ℤ) := by
  sorry

/-- On odd boards the longer half needs only a final query for each relevant top mask. -/
theorem oddZ (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n) :
    let T := runZ (a+1) U false a
    let H := runZ a U true a
    (∑ M ∈ masks H ∩ (center n a (a+1)).powerset, Support.sign M *
      pair k (atMask H M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  sorry

/-- With row symmetry on an odd board, one bottom prefix table supplies both factors. -/
theorem sharedZ (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (hu : Fast.SymmetricRows U) :
    let T := runZ (a+1) U false a
    (∑ M ∈ (masks T).image (mirrorMask n) ∩ (center n a (a+1)).powerset,
      sign M * pair k (viewZ a T M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  sorry

/-- For positive side, querying any destination mask agrees with the next integer layer. -/
theorem query_stepZ (hn : 0 < n) (U : ℤ → Fin n → Prop) (top : Bool)
    (hp : p < A) (M : Mask) :
    query U top p (fun C N => allowedZ A (p+1) top C N ∧ N ⊆ live n top (p+1))
        (runZ A U top p) M =
      atMask (runZ A U top (p+1)) M := by
  sorry

/-- For positive side, the integer recurrence gives exactly the real-guard table at each step. -/
theorem runZ_eq (hn : 0 < n) (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) :
    runZ A U top p = Grouped.run A U top p := by
  sorry

end DP622.Scaled

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
variable {n A p a b : ℕ}

/-- At every valid prefix length the sparse table equals the sum over explicit assignments. -/
theorem run_eq (U : ℤ → Fin n → Prop) (top : Bool) (hp : p ≤ A) (C : Col n) (M : Mask) :
    run A U top p (C,M) = byRows A p U top C M := by
  sorry

/-- At an odd cut, dropping both final guards preserves each product for disjoint column sets. -/
theorem pair_entry (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (C D : Col n) (hd : Disjoint C D) (M : Mask) :
    run a U true a (C,M) * run (a+1) U false (a+1) (D,M) =
      run a U true a (C,M) * finalGroup a U (run (a+1) U false a) M D := by
  sorry

/-- Before reaching height A, the candidate set contains every next supported mask. -/
theorem candidates_cover (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A) :
    masks (run A U top (p+1)) ⊆ candidates U top p (run A U top p) := by
  sorry

/-- For distinct target masks a fixed source mask is requested at most 4n+1 times in one layer. -/
theorem read_bound (V : Finset Mask) (I : Mask) (n p : ℕ) (top : Bool) :
    (∑ M ∈ V, ∑ o : Option (Fin n), ∑ J ∈ (incident n top p o).powerset,
      if I = prior (incident n top p o) M J then 1 else 0 : ℕ) ≤ 4*n+1 := by
  sorry

end DP622.Grouped
