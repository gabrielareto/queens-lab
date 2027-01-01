module

public import Specification
public import Queens.Thresholds

@[expose] public section

/-! Compare the direct combinatorial specification with the implementation. -/
namespace Verified
open Queens Queens.Score Queens.Transfer Statement

private theorem score_eq {q n v : Nat} {C : Placement q} :
    covers n C v ↔ score n C = v := by
  constructor
  · rintro ⟨L,nd,rfl,mem⟩
    exact Nat.le_antisymm
      ((marks_nodup n C).length_le_of_subset fun {z} hz => (mem z).mpr ((mem_marks z).mp hz))
      (nd.length_le_of_subset (l₂:=marks n C) fun {z} hz => (mem_marks z).mpr ((mem z).mp hz))
  · intro h
    exact ⟨marks n C, marks_nodup n C, h, mem_marks⟩

private theorem top_eq (q n v : Nat) : top q n v = Maximum q n v := by
  unfold top Maximum
  simp only [score_eq]
  apply propext
  constructor
  · exact fun h => ⟨h.1,fun C a => h.2 C _ a rfl⟩
  · exact fun h => ⟨h.1,fun C _ a e => e ▸ h.2 C a⟩

private theorem col_eq (q n v : Nat) : column q n v = IndependentMaximum q n v := by
  unfold column IndependentMaximum
  simp only [score_eq]
  apply propext
  constructor
  · exact fun h => ⟨h.1,fun C a b => h.2 C _ a b rfl⟩
  · exact fun h => ⟨h.1,fun C _ a b e => e ▸ h.2 C a b⟩

private theorem close_eq {q n v t : Nat} {C : Placement q} : close n v t C ↔ Near n v t C := by
  unfold close Near
  simp only [score_eq, exists_eq_left']
  exact Iff.rfl

theorem bounds : Statement.Bounds := by
  intro q t h
  unfold least first second
  simp only [top_eq, close_eq]
  exact Queens.least_cutoffs q t h

theorem deficits : Statement.Deficits := by
  intro q t n h hn
  unfold level
  simp only [top_eq, score_eq, exists_eq_left']
  exact Queens.exact_deficits q t n h hn

theorem columns : Statement.Columns := by
  intro q n h hn
  simp only [col_eq]
  exact Queens.independent_columns q n h hn
end Verified
