module

public import Queens.Frame

@[expose] public section

/-!
The replacement argument only needs an upper bound on the number of
overlaps. For each queen in the old placement, list one candidate for
each pair of nonparallel lines through it and the proposed new queen.
-/

namespace Queens.Overlap

open Queens.Frame

/-- Group the candidates by the line through x. The last entry in
each diagonal group uses integer division. For an actual lattice
intersection both divisions are exact. Extra entries are harmless. -/
private def crossings (x w : Cell) : List Cell :=
  let dx := x.1 - x.2
  let sx := x.1 + x.2
  let dw := w.1 - w.2
  let sw := w.1 + w.2
  ([(x.1, w.2), (x.1, x.1 - dw), (x.1, sw - x.1)] ++
   [(w.1, x.2), (x.2 + dw, x.2), (sw - x.2, x.2)]) ++
  ([(w.1, w.1 - dx), (w.2 + dx, w.2), ((sw + dx) / 2, (sw - dx) / 2)] ++
   [(w.1, sx - w.1), (sx - w.2, w.2), ((sx + dw) / 2, (sx - dw) / 2)])

private theorem mem_crossings {x w z : Cell} (safe : ¬ Hits w x)
    (hx : Hits x z) (hw : Hits w z) : z ∈ crossings x w := by
  rcases z with ⟨i, j⟩
  simp only [crossings, List.mem_append]
  unfold Hits at safe hw
  rcases hx with h | h | h | h
  · refine Or.inl (Or.inl ?_)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
    omega
  · refine Or.inl (Or.inr ?_)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
    omega
  · refine Or.inr (Or.inl ?_)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
    omega
  · refine Or.inr (Or.inr ?_)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
    omega

/-- The cells covered both by x and by P are contained in a list of
length at most twelve per old queen. Queens of P may attack each other. -/
theorem twelve {x : Cell} {P : List Cell} (safe : ∀ w ∈ P, ¬ Hits w x) :
    ∃ L : List Cell, L.length ≤ 12 * P.length ∧
      ∀ z, Hits x z → (∃ w ∈ P, Hits w z) → z ∈ L := by
  refine ⟨P.flatMap (crossings x), ?_, ?_⟩
  · have size : ∀ w, (crossings x w).length = 12 := fun _ => rfl
    simp only [List.length_flatMap, size, List.map_const', List.sum_replicate_nat]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  · rintro z hx ⟨w, hw, hit⟩
    exact List.mem_flatMap.mpr ⟨w, hw, mem_crossings (safe w hw) hx hit⟩

end Queens.Overlap
