module

public import Queens.Transfer
public import Queens.Lower
public import Queens.Shadow

@[expose] public section

/-! Theorem 1 on the ordinary board. The abstract geometric laws of Local
and Transfer are discharged by proved statements, with no imported mathematical
hypotheses. The additional column statement concerns independent queens. -/

namespace Queens
open Frame Score Transfer

private theorem single : Local.ShadowLaw := fun _ _ hx => Shadow.shadow hx
private theorem shared : Local.AttackLaw := fun _ _ _ hx hw ha => Shadow.attack hx hw ha

theorem nonattack_threshold (q t : Nat) :
    First q t (14*(q-1)+3+t) :=
  first_at single shared q t

/-- Both least cutoffs exist. The stronger lower bound comes from moving one queen. -/
theorem least_cutoffs (q t : Nat) (hq : 2 ≤ q) :
    ∃ a b, Least (First q t) a ∧ Least (Second q t) b ∧
      q+t/3+1 ≤ a ∧ a ≤ 14*(q-1)+3+t ∧ a ≤ b ∧ b ≤ 33*(q-1)+7+3*t := by
  have f := nonattack_threshold q t
  have s := second_at single shared q t
  obtain ⟨a,ha⟩ := least_exists f
  obtain ⟨b,hb⟩ := least_exists s
  have lower := Lower.strong hq ha.1.1.2 ha.1.2 single
  exact ⟨a,b,ha,hb, by omega,
    ha.2 _ f,ha.2 _ (first_of_second single shared hb.1),hb.2 _ s⟩

/-- Existence and full level-by-level equality, including zero and ties.
Witnesses for the maxima exist on both boards in the asserted range. -/
theorem exact_deficits (q t n : Nat) (hq : 2 ≤ q)
    (size : 33*(q-1)+7+3*t ≤ n) :
    ∃ v, Maximum q n v ∧ Maximum q (n+2) (v+8*q) ∧
      ∀ j, j ≤ t → ∀ C : Fin q → Cell, Level n v j C ↔ Level (n+2) (v+8*q) j C := by
  obtain ⟨v,a⟩ := maximum_exists (q:=q) (n:=n) (by omega)
  obtain ⟨w,b⟩ := maximum_exists (q:=q) (n:=n+2) (by omega)
  obtain ⟨rfl,_,e⟩ := step single shared size a b
  exact ⟨v,a,b,e⟩

def IndependentMaximum (q n v : Nat) : Prop :=
  (∃ C : Fin q → Cell, Valid n C ∧ Independent C ∧ score n C = v) ∧
    ∀ C : Fin q → Cell, Valid n C → Independent C → score n C ≤ v

private theorem same_maximum {q n v : Nat} (large : 14*(q-1)+3 ≤ n)
    (h : Maximum q n v) : IndependentMaximum q n v := by
  obtain ⟨C,hC,e⟩ := h.1
  have ind := (nonattack_threshold q 0).2 n v C large h ⟨hC,by omega⟩
  exact ⟨⟨C,hC,ind,e⟩,fun D hD _ => h.2 D hD⟩

/-- A376732, for the explicit tail only. This does not give the starting values. -/
theorem independent_columns (q n : Nat) (hq : 2 ≤ q) (large : 33*q ≤ n+26) :
    ∃ v, IndependentMaximum q n v ∧ IndependentMaximum q (n+2) (v+8*q) := by
  obtain ⟨v,a,b,_⟩ := exact_deficits q 0 n hq (by omega)
  exact ⟨v,same_maximum (by omega) a,same_maximum (by omega) b⟩

end Queens
