module

public import Std

@[expose] public section

/-!
The geometric step of the threshold argument (Lemma 3 and the proof of
Theorem 1 in results/thresholds/thresholds.tex). Work on the ordinary
integer lattice. The list in `fresh_count` enumerates exactly the newly
covered cells, once each, including on even boards with half-integral centre.
-/

namespace Queens.Frame

abbrev Cell := Int × Int

/-- The left endpoint is -⌊(n-1)/2⌋ when n is positive. For n = 0
the interval is empty. -/
def lo (n : Nat) : Int := (n : Int) / 2 + 1 - n
def hi (n : Nat) : Int := (n : Int) / 2

def Square (a b : Int) (z : Cell) : Prop :=
  a ≤ z.1 ∧ z.1 ≤ b ∧ a ≤ z.2 ∧ z.2 ≤ b

def Board (n : Nat) (z : Cell) : Prop := Square (lo n) (hi n) z

/-- The centre in each axis is c/2. The allowed radius is h/2. -/
def Small (c h : Int) (z : Cell) : Prop :=
  c - h ≤ 2 * z.1 ∧ 2 * z.1 ≤ c + h ∧
  c - h ≤ 2 * z.2 ∧ 2 * z.2 ≤ c + h

def Central {q : Nat} (n h : Nat) (C : Fin q → Cell) : Prop :=
  ∀ i, Small (lo n + hi n) h (C i)

/-- Sharing a queen line includes the case of the occupied cell. -/
def Hits (p z : Cell) : Prop :=
  p.1 = z.1 ∨ p.2 = z.2 ∨ p.1 - p.2 = z.1 - z.2 ∨ p.1 + p.2 = z.1 + z.2

def Independent {q : Nat} (C : Fin q → Cell) : Prop :=
  ∀ i j, i ≠ j → ¬ Hits (C i) (C j)

def Covered {q : Nat} (n : Nat) (C : Fin q → Cell) (z : Cell) : Prop :=
  Board n z ∧ ∃ i, Hits (C i) z

variable {q n h : Nat} {C : Fin q → Cell} {z : Cell}

/-- Express the left endpoint in the board convention of the paper. -/
theorem lo_eq (hn : 1 ≤ n) : lo n = -(((n - 1) / 2 : Nat) : Int) := by
  unfold lo
  omega

theorem lo_add_two (n : Nat) : lo (n + 2) = lo n - 1 := by unfold lo; omega
theorem hi_add_two (n : Nat) : hi (n + 2) = hi n + 1 := by unfold hi; omega

theorem central_add_two : Central (n + 2) h C ↔ Central n h C := by
  have he : lo (n + 2) + hi (n + 2) = lo n + hi n := by
    rw [lo_add_two, hi_add_two]
    omega
  unfold Central
  rw [he]

theorem central_board (hsize : 3 * h + 1 ≤ n) (hc : Central n h C) (i : Fin q) :
    Board n (C i) := by
  have hp := hc i
  unfold Board Square
  unfold Small lo hi at hp
  unfold lo hi
  omega

theorem board_add_two (hz : Board n z) : Board (n + 2) z := by
  unfold Board Square at *
  rw [lo_add_two, hi_add_two]
  omega

/-- Vertical, horizontal, and the two diagonal directions. -/
inductive Dir where
  | vert | horiz | up | down
  deriving DecidableEq

private def label : Dir → Cell → Int
  | .vert, z => z.1
  | .horiz, z => z.2
  | .up, z => z.1 - z.2
  | .down, z => z.1 + z.2

private theorem hits_iff {p z : Cell} :
    Hits p z ↔ ∃ d : Dir, label d p = label d z := by
  constructor
  · intro hp
    rcases hp with h1 | h2 | h3 | h4
    · exact ⟨.vert, h1⟩
    · exact ⟨.horiz, h2⟩
    · exact ⟨.up, h3⟩
    · exact ⟨.down, h4⟩
  · rintro ⟨d, he⟩
    cases d
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr (.inl he))
    · exact .inr (.inr (.inr he))

private def Rim (a b : Int) (z : Cell) : Prop :=
  Square (a - 1) (b + 1) z ∧ ¬ Square a b z

/-- Two ends of the chord through p in the enlarged square.
For each diagonal the sign of its offset from the centre determines
which edges contain the two ends. -/
private def ends (a b : Int) (p : Cell) : Dir → Cell × Cell
  | .vert => ((p.1, a - 1), (p.1, b + 1))
  | .horiz => ((a - 1, p.2), (b + 1, p.2))
  | .up =>
    let d := p.1 - p.2
    if 0 ≤ d then ((a - 1 + d, a - 1), (b + 1, b + 1 - d))
    else ((a - 1, a - 1 - d), (b + 1 + d, b + 1))
  | .down =>
    let s := p.1 + p.2
    if a + b ≤ s then ((s - (b + 1), b + 1), (b + 1, s - (b + 1)))
    else ((a - 1, s - (a - 1)), (s - (a - 1), a - 1))

private theorem ends_spec {a b : Int} {p z : Cell} (hp : Square a b p) (d : Dir) :
    (Rim a b z ∧ label d p = label d z) ↔
      z = (ends a b p d).1 ∨ z = (ends a b p d).2 := by
  rcases z with ⟨x, y⟩
  unfold Square at hp
  cases d <;> simp only [ends, Rim, Square, label]
  all_goals try split
  all_goals simp only [Prod.mk.injEq]
  all_goals omega

private theorem ends_ne {a b : Int} {p : Cell} (hp : Square a b p) (d : Dir) :
    (ends a b p d).1 ≠ (ends a b p d).2 := by
  unfold Square at hp
  cases d <;> simp only [ends]
  all_goals try split
  all_goals simp only [ne_eq, Prod.mk.injEq]
  all_goals omega

/-- The nonparallel intersection bound in doubled coordinates. -/
private theorem rim_same_dir {a b k : Int} {p r z : Cell} {d e : Dir}
    (hk : 3 * k ≤ b - a) (hp : Small (a + b) k p) (hr : Small (a + b) k r)
    (hz : Rim a b z) (hd : label d p = label d z) (he : label e r = label e z) :
    d = e := by
  unfold Small at hp hr
  unfold Rim Square at hz
  cases d <;> cases e <;> first | rfl | (simp only [label] at hd he; omega)

private abbrev Ray := Dir × Bool

private def rays : List Ray :=
  [(.vert, false), (.vert, true), (.horiz, false), (.horiz, true),
   (.up, false), (.up, true), (.down, false), (.down, true)]

private theorem rays_nodup : rays.Nodup := by decide

private theorem mem_rays (u : Ray) : u ∈ rays := by
  rcases u with ⟨d, b⟩
  cases d <;> cases b <;> decide

private def tip (a b : Int) (p : Cell) (u : Ray) : Cell :=
  if u.2 then (ends a b p u.1).2 else (ends a b p u.1).1

private theorem tip_spec {a b : Int} {p : Cell} (hp : Square a b p) (u : Ray) :
    Rim a b (tip a b p u) ∧ label u.1 p = label u.1 (tip a b p u) := by
  apply (ends_spec hp u.1).mpr
  unfold tip
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A common frame cell first forces the same direction. Independence then
forces the same queen, and distinct endpoints force the same ray. -/
private theorem tips_injective (hsize : 3 * h + 1 ≤ n) (hc : Central n h C)
    (hiC : Independent C) {i j : Fin q} {u v : Ray}
    (he : tip (lo n) (hi n) (C i) u = tip (lo n) (hi n) (C j) v) :
    i = j ∧ u = v := by
  have hp := central_board hsize hc i
  have hr := central_board hsize hc j
  have hx := tip_spec hp u
  have hy := tip_spec hr v
  rw [← he] at hy
  have hk : 3 * (h : Int) ≤ hi n - lo n := by unfold hi lo; omega
  have hd := rim_same_dir hk (hc i) (hc j) hx.1 hx.2 hy.2
  have hij : i = j := by
    apply Decidable.byContradiction
    intro hne
    apply hiC i j hne
    apply hits_iff.mpr
    rw [hd] at hx
    exact ⟨v.1, hx.2.trans hy.2.symm⟩
  subst j
  refine ⟨rfl, ?_⟩
  rcases u with ⟨du, bu⟩
  rcases v with ⟨dv, bv⟩
  change du = dv at hd
  subst dv
  cases bu <;> cases bv
  · rfl
  · exact False.elim (ends_ne hp du he)
  · exact False.elim (ends_ne hp du he.symm)
  · rfl

private def fresh (n : Nat) (C : Fin q → Cell) : List Cell :=
  (List.finRange q).flatMap (fun i => rays.map (tip (lo n) (hi n) (C i)))

private theorem fresh_nodup (hsize : 3 * h + 1 ≤ n) (hc : Central n h C)
    (hiC : Independent C) : (fresh n C).Nodup := by
  unfold fresh List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ rays_nodup
    intro u v huv he
    exact huv (tips_injective hsize hc hiC he).2
  · apply List.Pairwise.imp _ (List.nodup_finRange q)
    intro i j hij x hx y hy he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact hij (tips_injective hsize hc hiC he).1

private theorem fresh_length (n : Nat) (C : Fin q → Cell) :
    (fresh n C).length = 8 * q := by
  simp only [fresh, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, List.length_finRange]
  rw [Nat.mul_comm]
  rfl

private theorem mem_fresh (hsize : 3 * h + 1 ≤ n) (hc : Central n h C) (z : Cell) :
    z ∈ fresh n C ↔ Covered (n + 2) C z ∧ ¬ Covered n C z := by
  unfold fresh Covered Board
  rw [lo_add_two, hi_add_two]
  constructor
  · intro hz
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨hbig, hsmall⟩, hlabel⟩ := tip_spec (central_board hsize hc i) u
    exact ⟨⟨hbig, i, hits_iff.mpr ⟨u.1, hlabel⟩⟩, fun hs => hsmall hs.1⟩
  · rintro ⟨⟨hbig, i, hit⟩, hsmall⟩
    have hz : Rim (lo n) (hi n) z := ⟨hbig, fun hs => hsmall ⟨hs, i, hit⟩⟩
    obtain ⟨d, hl⟩ := hits_iff.mp hit
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ?_⟩
    rcases (ends_spec (central_board hsize hc i) d).mp ⟨hz, hl⟩ with hx | hx
    · exact ⟨(d, false), mem_rays _, hx.symm⟩
    · exact ⟨(d, true), mem_rays _, hx.symm⟩

/-- Enlarging a board by one frame adds exactly eight distinct covered
cells per queen when the configuration is independent and central. -/
theorem fresh_count (hsize : 3 * h + 1 ≤ n) (hc : Central n h C) (hiC : Independent C) :
    ∃ xs : List Cell, xs.Nodup ∧ xs.length = 8 * q ∧
      ∀ z, z ∈ xs ↔ Covered (n + 2) C z ∧ ¬ Covered n C z :=
  ⟨fresh n C, fresh_nodup hsize hc hiC, fresh_length n C, mem_fresh hsize hc⟩

end Queens.Frame
