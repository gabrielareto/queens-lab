module

public import Queens.Local
public import Queens.Cross

@[expose] public section

/-!
# Necessary size for eventual nonattack

Choose a queen with large radius in an optimum at the feasible side b.
Project it to another queen's row. The original column survives, as do
two further disjoint families of crossings with the other queens.
-/

namespace Queens.Lower
open Queens.Frame Queens.Score Queens.Local

variable {n q : Nat} {C : Fin q → Cell}

/-- The first coordinates of an independent placement are distinct. -/
private theorem count_axis (ind : Independent C) (a : Int) (d : Nat)
    (bounds : ∀ i, a ≤ (C i).1 ∧ (C i).1 < a + d) : q ≤ d := by
  let xs := (List.finRange q).map fun i => (C i).1
  let axis := (List.range d).map fun k : Nat => a + (k : Int)
  have nd : xs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange q)
    exact fun {i j} hij he => ind i j hij (Or.inl he)
  have sub : xs ⊆ axis := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have := bounds i
    exact List.mem_map.mpr ⟨((C i).1 - a).toNat, List.mem_range.mpr (by omega), by omega⟩
  simpa [xs, axis] using nd.length_le_of_subset sub

/-- If every doubled radius were below q−1, the first coordinates would
fit in an interval of at most q−1 consecutive integers. -/
private theorem far (n : Nat) (hq : 2 ≤ q) (ind : Independent C) :
    ∃ i, q - 1 ≤ radius n (C i) := by
  apply Classical.byContradiction
  intro h
  have contra : q ≤ q - 1 := by
    apply count_axis ind ((lo n + hi n - ((q : Int) - 1)) / 2 + 1) (q - 1)
    intro i
    have small : radius n (C i) < q - 1 := Nat.lt_of_not_ge (fun e => h ⟨i, e⟩)
    unfold radius at small
    omega
  omega

/-- A square that is preserved by moving i along its column. -/
private def Kept (n : Nat) (C : Fin q → Cell) (i : Fin q) (z : Cell) :=
  Board n z ∧ Hits (C i) z ∧
    ((C i).1 = z.1 ∨ ∃ j, j ≠ i ∧ Hits (C j) z)

/-- The whole column replaces the column crossings in the three-crossing
argument. The row and diagonal crossings are outside the column. -/
private theorem retained (valid : Valid n C) (ind : Independent C) (i : Fin q) :
    ∃ L : List Cell, L.Nodup ∧ L.length = n + 2*(q-1) ∧ ∀ z ∈ L, Kept n C i z := by
  let I := (List.finRange q).erase i
  have hI : I.Nodup := (List.nodup_finRange q).erase i
  have other {j} (hj : j ∈ I) : j ≠ i :=
    ((List.nodup_finRange q).mem_erase_iff.mp hj).1
  have sep {j} (hj : j ∈ I) : ¬ Hits (C i) (C j) := ind i j (Ne.symm (other hj))
  obtain ⟨f, hf, hgood⟩ := Queens.Cross.off_axis (valid.1 i)
  let A := (List.range n).map fun k : Nat => ((C i).1, lo n + (k : Int))
  let B := I.map fun j => ((C j).1, (C i).2)
  let D := I.map fun j => f (C j)
  have hA : A.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro k l ne e
    have eq := (Prod.mk.inj e).2
    omega
  have hB : B.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hI
    exact fun {j k} ne e => ind j k ne (Or.inl (Prod.mk.inj e).1)
  have hD : D.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hI
    intro j k ne e
    apply ind j k ne
    exact (hf _ _ e).elim Or.inl (fun eq => Or.inr (Or.inl eq))
  have hAB : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨hA, hB, ?_⟩
    intro x hx y hy e
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact sep hj (Or.inl (Prod.mk.inj e).1)
  refine ⟨A ++ B ++ D, List.nodup_append.mpr ⟨hAB, hD, ?_⟩, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, _, _, hfirst, hsecond⟩ := hgood _ (valid.1 k) (sep hk)
    rcases List.mem_append.mp hx with ha | hb
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      have eq := congrArg Prod.fst e.symm
      exact hfirst eq
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      have eq := congrArg Prod.snd e.symm
      exact hsecond eq
  · have hlen : I.length = q - 1 := by simp [I, List.length_erase_of_mem]
    simp only [A, B, D, List.length_append, List.length_map, List.length_range, hlen]
    omega
  · intro z hz
    rw [List.mem_append, List.mem_append] at hz
    rcases hz with (ha | hb) | hd
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hk
      refine ⟨⟨(valid.1 i).1, (valid.1 i).2.1, ?_⟩, Or.inl rfl, Or.inl rfl⟩
      simp only [lo, hi]
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact ⟨⟨(valid.1 j).1, (valid.1 j).2.1, (valid.1 i).2.2⟩,
        Or.inr (Or.inl rfl), Or.inr ⟨j, other hj, Or.inl rfl⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hboard, hhit, hjhit, _, _⟩ := hgood _ (valid.1 j) (sep hj)
      exact ⟨hboard, hhit, Or.inr ⟨j, other hj, hjhit⟩⟩

/-- Count a lost shadow after subtracting the cells known to survive. -/
private theorem loss_bound {old next S L : List Cell}
    (ho : old.Nodup) (hs : S.Nodup) (hl : L.Nodup)
    (sub : old ⊆ next ++ S) (both : ∀ z ∈ L, z ∈ next ∧ z ∈ S) :
    old.length + L.length ≤ next.length + S.length := by
  let R := S.filter fun z => decide (z ∉ L)
  have rem {z} (hz : z ∈ R) : z ∈ S ∧ z ∉ L :=
    ⟨(List.mem_filter.mp hz).1, of_decide_eq_true (List.mem_filter.mp hz).2⟩
  have nd : (R ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨hs.sublist (List.filter_sublist ..), hl, ?_⟩
    intro x hx y hy e
    subst y
    exact (rem hx).2 hy
  have len : (R ++ L).length ≤ S.length := by
    apply nd.length_le_of_subset
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => (rem h).1) (fun h => (both z h).2)
  have inc : old.length ≤ (next ++ R).length := by
    apply ho.length_le_of_subset
    intro z hz
    rw [List.mem_append]
    rcases List.mem_append.mp (sub hz) with h | h
    · exact Or.inl h
    · by_cases he : z ∈ L
      · exact Or.inl (both z he).1
      · exact Or.inr (List.mem_filter.mpr ⟨h, decide_eq_true he⟩)
  rw [List.length_append] at len inc
  omega

/-- Move a queen of doubled radius at least q−1 onto another queen's
row. Distinct first coordinates prevent collisions. -/
private theorem force_attack (hq : 2 ≤ q) (valid : Valid n C) (ind : Independent C)
    (single : ShadowLaw) :
    ∃ D : Fin q → Cell, Valid n D ∧ ¬Independent D ∧ score n C + 3*q ≤ score n D + 3*n := by
  obtain ⟨i, hi⟩ := far n hq ind
  obtain ⟨j, ne⟩ : ∃ j : Fin q, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, by intro e; have := congrArg Fin.val e; simp [h] at this⟩
    · exact ⟨⟨0, by omega⟩, by intro e; exact h (congrArg Fin.val e)⟩
  let y : Cell := ((C i).1, (C j).2)
  let D := swapIn C i y
  have byy : Board n y := ⟨(valid.1 i).1, (valid.1 i).2.1, (valid.1 j).2.2⟩
  have cols (k : Fin q) : (D k).1 = (C k).1 := by
    by_cases h : k = i
    · subst k
      simp [D, swapIn, y]
    · simp [D, swapIn, h]
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    unfold D swapIn
    split
    · exact byy
    · exact valid.1 k
  · intro a b e
    by_cases h : a = b
    · exact h
    · have eq := congrArg Prod.fst e
      rw [cols, cols] at eq
      exact False.elim (ind a b h (Or.inl eq))
  · intro hind
    apply hind i j ne
    exact Or.inr (Or.inl (by simp [D, swapIn, y, Ne.symm ne]))
  · obtain ⟨S, ns, len, mem⟩ := single n (C i) (valid.1 i)
    obtain ⟨L, nl, size, keep⟩ := retained valid ind i
    have sub : marks n C ⊆ marks n D ++ S := by
      intro z hz
      obtain ⟨hb, k, hk⟩ := (mem_marks z).mp hz
      rw [List.mem_append]
      by_cases e : k = i
      · subst k
        exact Or.inr ((mem z).mpr ⟨hb, hk⟩)
      · exact Or.inl ((mem_marks z).mpr ⟨hb, k, by simpa [D, swapIn, e] using hk⟩)
    have both : ∀ z ∈ L, z ∈ marks n D ∧ z ∈ S := by
      intro z hz
      obtain ⟨hb, hit, reason⟩ := keep z hz
      refine ⟨(mem_marks z).mpr ⟨hb, ?_⟩, (mem z).mpr ⟨hb, hit⟩⟩
      rcases reason with hcol | ⟨k, hk, hhit⟩
      · exact ⟨i, Or.inl ((cols i).trans hcol)⟩
      · exact ⟨k, by simpa [D, swapIn, hk] using hhit⟩
    have bound := loss_bound (marks_nodup n C) ns nl sub both
    unfold score
    omega

/-- Every feasible cutoff b for nonattack at deficit t satisfies
`3*q + t < 3*b`. Only the property at the cutoff itself is used. -/
theorem strong {q t b : Nat} (hq : 2 ≤ q) (hb : ∃ C : Fin q → Cell, Valid b C)
    (ok : ∀ (n v : Nat) (C : Fin q → Cell), b ≤ n → Maximum q n v → Near n v t C →
      Independent C)
    (single : ShadowLaw) : t + 3*q < 3*b := by
  obtain ⟨v, opt⟩ := maximum_feasible hb
  obtain ⟨C, vc, hc⟩ := opt.1
  have ind := ok b v C (Nat.le_refl _) opt ⟨vc, by omega⟩
  obtain ⟨D, vd, attack, loss⟩ := force_attack hq vc ind single
  apply Nat.lt_of_not_ge
  intro h
  exact attack (ok b v D (Nat.le_refl _) opt ⟨vd, by omega⟩)

/-- The lower estimate stated in Theorem 1 of the original note. -/
theorem lower {q t b : Nat} (hq : 2 ≤ q) (hb : ∃ C : Fin q → Cell, Valid b C)
    (ok : ∀ (n v : Nat) (C : Fin q → Cell), b ≤ n → Maximum q n v → Near n v t C →
      Independent C)
    (single : ShadowLaw) : max q (t / 4 + 1) ≤ b := by
  have := strong hq hb ok single
  omega

end Queens.Lower
