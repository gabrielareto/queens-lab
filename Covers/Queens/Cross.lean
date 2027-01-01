module

public import Queens.Frame

@[expose] public section

/-!
# Three shared squares per other queen

The improved radius in Theorem 1 of `results/thresholds/thresholds.tex`.
For a fixed queen, two families of crossings are on its row and column.
The third family is on its diagonals, in the direction with most room.
-/

namespace Queens.Cross
open Queens.Frame

private def reach (n : Nat) (x : Int) : Int :=
  max (hi n - x) (x - lo n)

/-- Take a step of size |d| toward a farthest endpoint. -/
private def step (n : Nat) (x d : Int) : Int :=
  if x - lo n ≤ hi n - x then x + (d.natAbs : Int) else x - (d.natAbs : Int)

private theorem step_spec {n : Nat} {x y w : Int}
    (hx : lo n ≤ x ∧ x ≤ hi n) (hw : lo n ≤ w ∧ w ≤ hi n)
    (hreach : reach n y ≤ reach n x) (hne : w ≠ y) :
    let a := step n x (w - y)
    (lo n ≤ a ∧ a ≤ hi n) ∧ a ≠ x ∧ (a - x = w - y ∨ a - x = y - w) := by
  unfold reach at hreach
  unfold step
  split <;> omega

/-- Pick one orientation for the entire configuration. The new crossing
retains a coordinate of the other queen and avoids both axes through p. -/
theorem off_axis {n : Nat} {p : Cell} (hp : Board n p) :
    ∃ f : Cell → Cell,
      (∀ w v, f w = f v → w.1 = v.1 ∨ w.2 = v.2) ∧
      ∀ w, Board n w → ¬Hits p w →
        Board n (f w) ∧ Hits p (f w) ∧ Hits w (f w) ∧
        (f w).1 ≠ p.1 ∧ (f w).2 ≠ p.2 := by
  by_cases h : reach n p.2 ≤ reach n p.1
  · refine ⟨fun w => (step n p.1 (w.2 - p.2), w.2), ?_, ?_⟩
    · exact fun _ _ he => Or.inr (Prod.mk.inj he).2
    · intro w hw hne
      have hy : w.2 ≠ p.2 := fun e => hne (Or.inr (Or.inl e.symm))
      obtain ⟨hb, ha, hd⟩ := step_spec ⟨hp.1, hp.2.1⟩ hw.2.2 h hy
      refine ⟨⟨hb.1, hb.2, hw.2.2⟩, ?_, Or.inr (Or.inl rfl), ha, hy⟩
      simp only [Hits]
      omega
  · refine ⟨fun w => (w.1, step n p.2 (w.1 - p.1)), ?_, ?_⟩
    · exact fun _ _ he => Or.inl (Prod.mk.inj he).1
    · intro w hw hne
      have hx : w.1 ≠ p.1 := fun e => hne (Or.inl e.symm)
      have hr : reach n p.1 ≤ reach n p.2 := by omega
      obtain ⟨hb, ha, hd⟩ := step_spec hp.2.2 ⟨hw.1, hw.2.1⟩ hr hx
      refine ⟨⟨hw.1, hw.2.1, hb⟩, ?_, Or.inl rfl, hx, ha⟩
      simp only [Hits]
      omega

variable {n q : Nat} {C : Fin q → Cell}

/-- A crossing that preserves either coordinate determines its source
queen, because all queens have distinct coordinates on each axis. -/
private theorem distinct_crossings (ind : Independent C) {I : List (Fin q)}
    (hi : I.Nodup) {f : Cell → Cell}
    (h : ∀ w v, f w = f v → w.1 = v.1 ∨ w.2 = v.2) :
    (I.map (fun j => f (C j))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ hi
  intro j k hjk e
  apply ind j k hjk
  exact (h _ _ e).elim Or.inl (fun eq => Or.inr (Or.inl eq))

/-- For any queen i in a nonattacking configuration, at least
`3 * (q - 1)` distinct cells of its closed neighbourhood are already
covered by other queens. No radius or minimum side is assumed. -/
theorem three (valid : ∀ i, Board n (C i)) (ind : Independent C) (i : Fin q) :
    ∃ L : List Cell, L.Nodup ∧ L.length = 3 * (q - 1) ∧
      ∀ z ∈ L, Board n z ∧ Hits (C i) z ∧ ∃ j, j ≠ i ∧ Hits (C j) z := by
  let I := (List.finRange q).erase i
  have hI : I.Nodup := (List.nodup_finRange q).erase i
  have other {j} (hj : j ∈ I) : j ≠ i :=
    ((List.nodup_finRange q).mem_erase_iff.mp hj).1
  have sep {j} (hj : j ∈ I) : ¬ Hits (C i) (C j) := ind i j (Ne.symm (other hj))
  obtain ⟨f, hf, hgood⟩ := off_axis (valid i)
  let row : Cell → Cell := fun w => (w.1, (C i).2)
  let col : Cell → Cell := fun w => ((C i).1, w.2)
  let A := I.map fun j => row (C j)
  let B := I.map fun j => col (C j)
  let D := I.map fun j => f (C j)
  have hA : A.Nodup :=
    distinct_crossings (f := row) ind hI (fun _ _ e => Or.inl (Prod.mk.inj e).1)
  have hB : B.Nodup :=
    distinct_crossings (f := col) ind hI (fun _ _ e => Or.inr (Prod.mk.inj e).2)
  have hD : D.Nodup := distinct_crossings ind hI hf
  have hAB : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨hA, hB, ?_⟩
    intro x hx y hy e
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact sep hj (Or.inl (Prod.mk.inj e).1.symm)
  refine ⟨A ++ B ++ D, List.nodup_append.mpr ⟨hAB, hD, ?_⟩, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, _, _, hfirst, hsecond⟩ := hgood _ (valid k) (sep hk)
    rcases List.mem_append.mp hx with ha | hb
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      have eq := congrArg Prod.snd e.symm
      exact hsecond eq
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      have eq := congrArg Prod.fst e.symm
      exact hfirst eq
  · have hlen : I.length = q - 1 := by
      rw [show I = (List.finRange q).erase i from rfl,
        List.length_erase_of_mem (List.mem_finRange i), List.length_finRange]
    simp only [A, B, D, List.length_append, List.length_map, hlen]
    omega
  · intro z hz
    rw [List.mem_append, List.mem_append] at hz
    rcases hz with (ha | hb) | hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact ⟨⟨(valid j).1, (valid j).2.1, (valid i).2.2⟩,
        Or.inr (Or.inl rfl), j, other hj, Or.inl rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact ⟨⟨(valid i).1, (valid i).2.1, (valid j).2.2⟩,
        Or.inl rfl, j, other hj, Or.inr (Or.inl rfl)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hboard, hhit, hjhit, _, _⟩ := hgood _ (valid j) (sep hj)
      exact ⟨hboard, hhit, j, other hj, hjhit⟩

end Queens.Cross
