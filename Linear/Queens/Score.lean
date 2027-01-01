module

public import Queens.Frame

@[expose] public section

/-!
Actual finite board scores. Coordinates are fixed. Indexing the queens by
Fin q makes deletion convenient. No ordering condition or symmetry quotient
is imposed. Putting the same set into another order preserves its score.
-/
namespace Queens.Score
open Queens.Frame

def distinct : List Cell → List Cell
  | [] => []
  | a :: xs => let ys := distinct xs; if a ∈ ys then ys else a :: ys

private theorem distinct_spec (xs : List Cell) :
    (distinct xs).Nodup ∧ ∀ z, z ∈ distinct xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    dsimp only
    split
    · rename_i hx
      refine ⟨ih.1, fun z => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ ((ih.2 x).mp hx)) id⟩
    · rename_i hx
      exact ⟨List.nodup_cons.mpr ⟨hx, ih.1⟩, fun z => by simp [ih.2]⟩

def axis (n : Nat) := (List.range n).map fun (i : Nat) => lo n + (i : Int)
private theorem mem_axis (n : Nat) (x : Int) :
    x ∈ axis n ↔ lo n ≤ x ∧ x ≤ hi n := by
  simp only [axis, List.mem_map, List.mem_range]
  unfold lo hi
  constructor
  · rintro ⟨i, hi, hx⟩
    omega
  · intro hx
    exact ⟨(x - ((n : Int) / 2 + 1 - n)).toNat, by omega, by omega⟩

def cells (n : Nat) : List Cell :=
  distinct ((axis n).flatMap fun x => (axis n).map fun y => (x,y))

theorem mem_cells (n : Nat) (z : Cell) : z ∈ cells n ↔ Board n z := by
  obtain ⟨a,b⟩ := z
  unfold cells
  rw [(distinct_spec _).2]
  simp [List.mem_flatMap, mem_axis, Board, Square, and_assoc, and_left_comm, and_comm]

variable {q n v t j : Nat} {C : Fin q → Cell}
open scoped Classical

noncomputable def marks (n : Nat) (C : Fin q → Cell) : List Cell :=
  (cells n).filter fun z => decide (Covered n C z)

theorem mem_marks (z : Cell) : z ∈ marks n C ↔ Covered n C z := by
  simp only [marks, List.mem_filter, decide_eq_true_eq, mem_cells]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

theorem marks_nodup (n : Nat) (C : Fin q → Cell) : (marks n C).Nodup :=
  List.Nodup.sublist (List.filter_sublist ..) (distinct_spec _).1

noncomputable def score (n : Nat) (C : Fin q → Cell) := (marks n C).length

def Valid (n : Nat) (C : Fin q → Cell) : Prop :=
  (∀ i, Board n (C i)) ∧ ∀ i j, C i = C j → i = j

def Maximum (q n v : Nat) : Prop :=
  (∃ C : Fin q → Cell, Valid n C ∧ score n C = v) ∧
  ∀ C : Fin q → Cell, Valid n C → score n C ≤ v

def Level (n v j : Nat) (C : Fin q → Cell) : Prop :=
  Valid n C ∧ score n C + j = v

def Near (n v t : Nat) (C : Fin q → Cell) : Prop :=
  Valid n C ∧ v ≤ score n C + t

theorem initial (hq : q ≤ n) : ∃ C : Fin q → Cell, Valid n C := by
  refine ⟨fun i => (lo n, lo n + (i.val : Int)), ?_, ?_⟩
  · intro i
    simp only [Board, Square, lo, hi]
    have := i.isLt
    omega
  · intro i j h
    have := congrArg Prod.snd h
    dsimp at this
    apply Fin.ext
    omega

private theorem maximum_of_bound (existsC : ∃ C : Fin q → Cell, Valid n C)
    (b : Nat) (ub : ∀ C : Fin q → Cell, Valid n C → score n C ≤ b) :
    ∃ v, Maximum q n v := by
  induction b with
  | zero =>
    obtain ⟨C,h⟩ := existsC
    exact ⟨0, ⟨C, h, Nat.eq_zero_of_le_zero (ub _ h)⟩, ub⟩
  | succ b ih =>
    by_cases h : ∃ C : Fin q → Cell, Valid n C ∧ score n C = b+1
    · exact ⟨b+1, h, ub⟩
    · apply ih
      intro C hc
      have hne : score n C ≠ b+1 := fun e => h ⟨C,hc,e⟩
      have := ub C hc
      omega

theorem maximum_feasible (existence : ∃ C : Fin q → Cell, Valid n C) : ∃ v, Maximum q n v := by
  apply maximum_of_bound existence (cells n).length
  intro C _
  exact (marks_nodup n C).length_le_of_subset fun {_} h => (List.mem_filter.mp h).1

theorem maximum_exists (hq : q ≤ n) : ∃ v, Maximum q n v :=
  maximum_feasible (initial hq)

theorem score_by_fresh {xs : List Cell} (nd : xs.Nodup) (len : xs.length = 8*q)
    (spec : ∀ z, z ∈ xs ↔ Covered (n+2) C z ∧ ¬ Covered n C z) :
    score (n+2) C = score n C + 8*q := by
  have hp : (marks n C ++ xs).Nodup := by
    refine List.nodup_append.mpr ⟨marks_nodup n C,nd,?_⟩
    intro a ha b hb e
    subst b
    exact ((spec a).mp hb).2 ((mem_marks a).mp ha)
  have he (z : Cell) : z ∈ marks n C ++ xs ↔ z ∈ marks (n+2) C := by
    rw [List.mem_append, mem_marks, spec, mem_marks]
    exact ⟨fun h => h.elim (fun old => ⟨board_add_two old.1,old.2⟩) And.left,
      fun h => by
        by_cases ho : Covered n C z
        · exact Or.inl ho
        · exact Or.inr ⟨h,ho⟩⟩
  have eq := Nat.le_antisymm
    ((marks_nodup (n+2) C).length_le_of_subset (l₂ := marks n C ++ xs) fun {z} => (he z).mpr)
    (hp.length_le_of_subset fun {z} => (he z).mp)
  simpa [score, len] using eq

end Queens.Score
