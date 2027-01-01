module

public import Queens.Frame

@[expose] public section

/-!
A single queen's shadow and the bound on new coverage when a queen
shares any line with another queen. Both counts use actual lattice cells.
-/

namespace Queens.Shadow
open Queens.Frame

/-- Twice the Chebyshev distance to the geometric centre. -/
def rad (n : Nat) (x : Cell) : Nat :=
  max (2 * x.1 - (lo n + hi n)).natAbs (2 * x.2 - (lo n + hi n)).natAbs

variable {n : Nat} {x w z : Cell} {d e : Dir}

private def aligned (x : Cell) : Dir → Cell → Prop
  | .vert, z => x.1 = z.1
  | .horiz, z => x.2 = z.2
  | .up, z => x.1 - x.2 = z.1 - z.2
  | .down, z => x.1 + x.2 = z.1 + z.2

private theorem hits_iff : Hits x z ↔ ∃ d, aligned x d z := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨.vert, h⟩
    · exact ⟨.horiz, h⟩
    · exact ⟨.up, h⟩
    · exact ⟨.down, h⟩
  · rintro ⟨d,h⟩
    cases d
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- Enumerate an inclusive integer interval. -/
private def interval (a b : Int) : List Int :=
  (List.range (b + 1 - a).toNat).map fun (i : Nat) => a + (i : Int)

private theorem interval_nodup (a b : Int) : (interval a b).Nodup := by
  unfold interval List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j h he
  omega

private theorem mem_interval (a b u : Int) : u ∈ interval a b ↔ a ≤ u ∧ u ≤ b := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,hu⟩
    omega
  · intro hu
    exact ⟨(u-a).toNat, by omega, by omega⟩

/-- The parameter is the y coordinate on verticals and x otherwise. -/
private def point (x : Cell) : Dir → Int → Cell
  | .vert, t => (x.1, t)
  | .horiz, t => (t, x.2)
  | .up, t => (t, t - (x.1 - x.2))
  | .down, t => (t, x.1 + x.2 - t)

/-- Intersect the coordinate bounds from both axes. -/
private def param (n : Nat) (x : Cell) : Dir → List Int
  | .vert | .horiz => interval (lo n) (hi n)
  | .up =>
    let k := x.1 - x.2
    interval (max (lo n) (lo n + k)) (min (hi n) (hi n + k))
  | .down =>
    let s := x.1 + x.2
    interval (max (lo n) (s - hi n)) (min (hi n) (s - lo n))

private def line (n : Nat) (x : Cell) (d : Dir) : List Cell :=
  (param n x d).map (point x d)

private theorem line_nodup (n : Nat) (x : Cell) (d : Dir) : (line n x d).Nodup := by
  have hp : (param n x d).Nodup := by cases d <;> simp only [param] <;> apply interval_nodup
  unfold line List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ hp
  intro u v huv he
  cases d <;> simp only [point, Prod.mk.injEq] at he <;> omega

private theorem mem_line (hx : Board n x) (d : Dir) (z : Cell) :
    z ∈ line n x d ↔ Board n z ∧ aligned x d z := by
  rcases z with ⟨u,v⟩
  unfold Board Square at hx
  unfold line
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, he⟩
    cases d <;> simp only [point, Prod.mk.injEq, param, mem_interval, Board, Square,
      aligned] at ht he ⊢ <;> omega
  · intro hz
    cases d
    · refine ⟨v, ?_⟩
      simp [point, param, mem_interval, Board, Square, aligned] at hz ⊢
      omega
    all_goals
      refine ⟨u, ?_⟩
      simp [point, param, mem_interval, Board, Square, aligned] at hz ⊢
      omega

/-- How much shorter this line is than a full row. -/
private def deficit (n : Nat) (x : Cell) : Dir → Nat
  | .vert | .horiz => 0
  | .up => (x.1 - x.2).natAbs
  | .down => (x.1 + x.2 - (lo n + hi n)).natAbs

private theorem line_length (hx : Board n x) (d : Dir) :
    (line n x d).length + deficit n x d = n := by
  have hspan : hi n - lo n + 1 = (n : Int) := by unfold hi lo; omega
  unfold Board Square at hx
  cases d <;> simp only [line, param, interval, List.length_map, List.length_range, deficit]
  all_goals omega

private theorem rad_eq (n : Nat) (x : Cell) :
    rad n x = deficit n x .up + deficit n x .down := by
  unfold rad
  simp only [deficit]
  omega

/-- Remove the occupied cell before combining lines. -/
private def beam (n : Nat) (x : Cell) (d : Dir) : List Cell := (line n x d).erase x

private theorem mem_beam (hx : Board n x) (d : Dir) (z : Cell) :
    z ∈ beam n x d ↔ z ≠ x ∧ Board n z ∧ aligned x d z := by
  unfold beam
  constructor
  · intro hm
    refine ⟨?_, (mem_line hx d z).mp (List.mem_of_mem_erase hm)⟩
    intro he
    subst z
    exact (line_nodup n x d).not_mem_erase hm
  · rintro ⟨hne,hz⟩
    exact (List.mem_erase_of_ne hne).mpr ((mem_line hx d z).mpr hz)

private theorem beam_length (hx : Board n x) (d : Dir) :
    (beam n x d).length + deficit n x d + 1 = n := by
  have hm := (mem_line hx d x).mpr ⟨hx, by cases d <;> rfl⟩
  have hpos := List.length_pos_of_mem hm
  have hlen := line_length hx d
  unfold beam
  rw [List.length_erase_of_mem hm]
  omega

private theorem unique_dir (hne : z ≠ x) (hd : aligned x d z) (he : aligned x e z) :
    d = e := by
  cases d <;> cases e <;> first | rfl |
    (exfalso; apply hne; apply Prod.ext <;> simp only [aligned] at hd he <;> omega)

private def dirs : List Dir := [.vert, .horiz, .up, .down]

private theorem dirs_nodup : dirs.Nodup := by decide
private theorem mem_dirs (d : Dir) : d ∈ dirs := by cases d <;> decide

private def shadowList (n : Nat) (x : Cell) : List Cell :=
  x :: dirs.flatMap (beam n x)

private theorem shadow_nodup (hx : Board n x) : (shadowList n x).Nodup := by
  unfold shadowList
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hm
    exact ((mem_beam hx d x).mp hd).1 rfl
  · unfold List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun d _ => (line_nodup n x d).erase x
    · apply List.Pairwise.imp _ dirs_nodup
      intro d e hde a ha b hb he
      subst b
      obtain ⟨hne,_,hd⟩ := (mem_beam hx d a).mp ha
      exact hde (unique_dir hne hd ((mem_beam hx e a).mp hb).2.2)

private theorem shadow_length (hx : Board n x) :
    (shadowList n x).length + rad n x + 3 = 4 * n := by
  have hv := beam_length hx .vert
  have hh := beam_length hx .horiz
  have hu := beam_length hx .up
  have hd := beam_length hx .down
  simp only [deficit] at hv hh
  simp only [shadowList, dirs, List.flatMap_cons, List.flatMap_nil,
    List.length_cons, List.length_append, List.length_nil, rad_eq]
  omega

private theorem mem_shadow (hx : Board n x) (z : Cell) :
    z ∈ shadowList n x ↔ Board n z ∧ Hits x z := by
  unfold shadowList
  rw [List.mem_cons, List.mem_flatMap, hits_iff]
  constructor
  · rintro (rfl | ⟨d,_,hd⟩)
    · exact ⟨hx,.vert,rfl⟩
    · obtain ⟨_,hz,ha⟩ := (mem_beam hx d z).mp hd
      exact ⟨hz,d,ha⟩
  · rintro ⟨hz,d,hd⟩
    by_cases h : z = x
    · exact Or.inl h
    · exact Or.inr ⟨d,mem_dirs d,(mem_beam hx d z).mpr ⟨h,hz,hd⟩⟩

/-- Count a queen's occupied cell once, then add all remaining cells on
the row, column and both diagonals. -/
theorem shadow {n : Nat} {x : Cell} (hx : Board n x) :
    ∃ S : List Cell, S.Nodup ∧ S.length + rad n x + 3 = 4 * n ∧
      ∀ z, z ∈ S ↔ Board n z ∧ Hits x z :=
  ⟨shadowList n x, shadow_nodup hx, shadow_length hx, mem_shadow hx⟩

private theorem beams_bound (hx : Board n x) (ds : List Dir) :
    (ds.flatMap (beam n x)).length ≤ ds.length * (n - 1) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := beam_length hx d
    omega

private theorem shared (hw : aligned x d w) (hz : aligned x d z) : Hits w z := by
  apply hits_iff.mpr
  refine ⟨d, ?_⟩
  cases d <;> simp only [aligned] at hw hz ⊢ <;> omega

/-- Drop a whole common line. Each of the other three contributes at most
n-1 cells, since the queen's position has already been covered. -/
theorem attack {n : Nat} {x w : Cell} (hx : Board n x) (_hw : Board n w)
    (ha : Hits x w) :
    ∃ L : List Cell, L.length ≤ 3 * (n - 1) ∧
      ∀ z, Board n z → Hits x z → ¬ Hits w z → z ∈ L := by
  -- In fact the estimate only needs the second queen's line.
  obtain ⟨d,hd⟩ := hits_iff.mp ha
  refine ⟨(dirs.erase d).flatMap (beam n x), ?_, ?_⟩
  · have hb := beams_bound hx (dirs.erase d)
    rw [List.length_erase_of_mem (mem_dirs d)] at hb
    exact hb
  · intro z hz hhit hnot
    obtain ⟨e,he⟩ := hits_iff.mp hhit
    have hne : e ≠ d := by
      intro h
      subst e
      exact hnot (shared hd he)
    have hzx : z ≠ x := by
      intro h
      subst z
      exact hnot (shared hd (by cases d <;> rfl))
    exact List.mem_flatMap.mpr ⟨e, (List.mem_erase_of_ne hne).mpr (mem_dirs e),
      (mem_beam hx e z).mpr ⟨hzx,hz,he⟩⟩

end Queens.Shadow
