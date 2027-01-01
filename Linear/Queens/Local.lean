module

public import Queens.Score
public import Queens.Perimeter

@[expose] public section

/-! Marginal coverage by one queen, expressed as inequalities on finite unions.
The local geometric lemmas are supplied as parameters here and discharged in
Queens.Thresholds. All scores include the occupied squares. -/
namespace Queens.Local
open Queens.Frame Queens.Score
open scoped Classical

variable {q n v t : Nat} {C : Fin q → Cell}

private theorem split_length (L : List Cell) (p : Cell → Bool) :
    (L.filter p).length + (L.filter fun z => !(p z)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h, List.filter] <;> omega

/-- Count a union by assigning the common cells to the first list. -/
private theorem union_bound {S B D L : List Cell} (d : D.Nodup) (l : L.Nodup)
    (cover : ∀ z ∈ D, z ∈ B ∨ z ∈ S) (both : ∀ z ∈ L, z ∈ B ∧ z ∈ S) :
    D.length + L.length ≤ B.length + S.length := by
  let p := fun z => decide (z ∈ B)
  have ih : (D.filter p).length ≤ B.length :=
    (d.sublist (List.filter_sublist ..)).length_le_of_subset fun {_} hz =>
      of_decide_eq_true (List.mem_filter.mp hz).2
  let R := D.filter fun z => !(p z)
  have rem (z) (hz : z ∈ R) : z ∉ B ∧ z ∈ S := by
    have ne : z ∉ B := by
      have := (List.mem_filter.mp hz).2
      simpa [p] using this
    exact ⟨ne, (cover z (List.mem_filter.mp hz).1).resolve_left ne⟩
  have nd : (R ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨d.sublist (List.filter_sublist ..), l, ?_⟩
    intro x hx y hy e
    subst y
    exact (rem x hx).1 (both x hy).1
  have rh : (R ++ L).length ≤ S.length := by
    apply nd.length_le_of_subset
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => (rem z h).2) (fun h => (both z h).2)
  rw [List.length_append] at rh
  have sum : (D.filter p).length + R.length = D.length := split_length D p
  omega

def radius (n : Nat) (x : Cell) :=
  max (2*x.1 - (lo n + hi n)).natAbs (2*x.2 - (lo n + hi n)).natAbs

def rest (C : Fin q → Cell) (i : Fin q) := ((List.finRange q).erase i).map C

theorem mem_rest {i : Fin q} {w : Cell} :
    w ∈ rest C i ↔ ∃ j, j ≠ i ∧ C j = w := by
  simp [rest, (List.nodup_finRange q).mem_erase_iff]

theorem rest_len (C : Fin q → Cell) (i : Fin q) : (rest C i).length = q-1 := by
  simp [rest, List.length_erase_of_mem]

noncomputable def base (n : Nat) (C : Fin q → Cell) (i : Fin q) :=
  (cells n).filter fun z => decide (∃ w ∈ rest C i, Hits w z)

theorem mem_base {i : Fin q} {z : Cell} :
    z ∈ base n C i ↔ Board n z ∧ ∃ w ∈ rest C i, Hits w z := by
  simp [base, mem_cells]

theorem base_nd (n : Nat) (C : Fin q → Cell) (i : Fin q) :
    (base n C i).Nodup := by
  apply List.Nodup.sublist (l₁ := base n C i) (l₂ := marks n C) _ (marks_nodup n C)
  have e : base n C i = (marks n C).filter
      (fun z => decide (∃ w ∈ rest C i, Hits w z)) := by
    unfold marks base
    rw [List.filter_filter]
    apply List.filter_congr
    intro z hz
    have bz := (mem_cells n z).mp hz
    by_cases h : ∃ w ∈ rest C i, Hits w z
    · have hcov : Covered n C z := by
        obtain ⟨w, hw, hhit⟩ := h
        obtain ⟨j, _, rfl⟩ := mem_rest.mp hw
        exact ⟨bz, j, hhit⟩
      simp [h, hcov]
    · simp [h]
  rw [e]
  exact List.filter_sublist ..

def swapIn (C : Fin q → Cell) (i : Fin q) (y : Cell) : Fin q → Cell :=
  fun j => if j = i then y else C j

theorem swap_valid (hc : Valid n C) {i : Fin q} {y : Cell}
    (hy : Board n y) (safe : ∀ w ∈ rest C i, ¬ Hits w y) : Valid n (swapIn C i y) := by
  have ne (j : Fin q) (hj : j ≠ i) : C j ≠ y :=
    fun h => safe (C j) (mem_rest.mpr ⟨j,hj,rfl⟩) (Or.inl (congrArg Prod.fst h))
  constructor
  · intro j
    unfold swapIn
    split
    · exact hy
    · exact hc.1 j
  · intro a b
    unfold swapIn
    split <;> split
    · intro; exact (by subst a; subst b; rfl)
    · intro e; exact False.elim (ne b (by assumption) e.symm)
    · intro e; exact False.elim (ne a (by assumption) e)
    · exact hc.2 a b

def ShadowLaw := ∀ n : Nat, ∀ x : Cell, Board n x →
  ∃ S : List Cell, S.Nodup ∧ S.length + radius n x + 3 = 4*n ∧
    ∀ z, z ∈ S ↔ Board n z ∧ Hits x z

def OverlapLaw := ∀ (x : Cell) (P : List Cell), (∀ w ∈ P, ¬ Hits w x) →
  ∃ L : List Cell, L.length ≤ 12 * P.length ∧
    ∀ z, Hits x z → (∃ w ∈ P, Hits w z) → z ∈ L

def AttackLaw := ∀ n : Nat, ∀ x w : Cell, Board n x → Board n w → Hits x w →
  ∃ L : List Cell, L.length ≤ 3*(n-1) ∧ ∀ z, Board n z → Hits x z → ¬Hits w z → z ∈ L

def CrossingLaw := ∀ {n q : Nat} {C : Fin q → Cell}, (∀ i, Board n (C i)) →
  Independent C → ∀ i, ∃ L : List Cell, L.Nodup ∧ L.length = 3*(q-1) ∧
    ∀ z ∈ L, Board n z ∧ Hits (C i) z ∧ ∃ j, j ≠ i ∧ Hits (C j) z

theorem replacement (single : ShadowLaw) (overlap : OverlapLaw)
    (hsize : 2*(q-1)+3 ≤ n) (opt : Maximum q n v) (near : Near n v t C)
    (i : Fin q) :
    (base n C i).length + 4*n ≤ score n C + (14*(q-1)+2+t) + 3 := by
  have len := rest_len C i
  have h : 2*(rest C i).length + 3 ≤ n := by omega
  obtain ⟨y, hy, safe⟩ := Perimeter.exists_free (rest C i) n h
  have byy : Board n y := Perimeter.central_onBoard h hy
  have rd : radius n y ≤ 2*(q-1)+2 := by
    unfold Perimeter.Central Perimeter.epsilon at hy
    unfold radius lo hi
    split at hy <;> omega
  obtain ⟨S, nd, sz, mem⟩ := single n y byy
  obtain ⟨L, ls, inter⟩ := overlap y (rest C i) safe
  let B := base n C i
  let D := marks n (swapIn C i y)
  have bd (z : Cell) (hz : z ∈ B) : z ∈ D := by
    obtain ⟨bz,w,hw,ht⟩ := mem_base.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_rest.mp hw
    exact (mem_marks z).mpr ⟨bz,j,by simpa [swapIn,hj] using ht⟩
  have sd (z : Cell) (hz : z ∈ S) : z ∈ D := by
    obtain ⟨bz,ht⟩ := (mem z).mp hz
    exact (mem_marks z).mpr ⟨bz,i,by simpa [swapIn] using ht⟩
  let p := fun z => decide (z ∈ B)
  have low : (S.filter p).length ≤ L.length := by
    apply (nd.sublist (List.filter_sublist ..)).length_le_of_subset
    intro z hz
    obtain ⟨hs,hb⟩ := List.mem_filter.mp hz
    exact inter z ((mem z).mp hs).2 (mem_base.mp (of_decide_eq_true hb)).2
  let R := S.filter fun z => !(p z)
  have dis : (B ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨base_nd n C i,nd.sublist (List.filter_sublist ..),?_⟩
    intro a ha b hb e
    subst b
    have := (List.mem_filter.mp hb).2
    simp [p,ha] at this
  have inc : (B ++ R).length ≤ D.length := by
    apply dis.length_le_of_subset
    intro z hz
    exact (List.mem_append.mp hz).elim (bd z) (fun hr => sd z (List.mem_filter.mp hr).1)
  have eq : (S.filter p).length + R.length = S.length := split_length S p
  have up : D.length ≤ v := opt.2 _ (swap_valid near.1 byy safe)
  have nt := near.2
  rw [List.length_append] at inc
  change B.length + 4*n ≤ _
  omega

end Queens.Local

namespace Queens.Local
open Queens.Frame Queens.Score
variable {q n v t : Nat} {C : Fin q → Cell}

private theorem marks_in {z : Cell} (hz : z ∈ marks n C) (i : Fin q) :
    z ∈ base n C i ∨ (Board n z ∧ Hits (C i) z) := by
  obtain ⟨hb,j,hj⟩ := (mem_marks z).mp hz
  by_cases e : j = i
  · subst j
    exact Or.inr ⟨hb,hj⟩
  · exact Or.inl (mem_base.mpr ⟨hb,C j,mem_rest.mpr ⟨j,e,rfl⟩,hj⟩)

theorem nonattack (single : ShadowLaw) (overlap : OverlapLaw) (attack : AttackLaw)
    (hsize : 14*(q-1)+3+t ≤ n) (opt : Maximum q n v) (near : Near n v t C) :
    Independent C := by
  intro i j ne hit
  have bound := replacement single overlap (by omega) opt near i
  obtain ⟨L,hl,mem⟩ := attack n (C i) (C j) (near.1.1 i) (near.1.1 j) hit
  have sub : marks n C ⊆ base n C i ++ L := by
    intro z hz
    rw [List.mem_append]
    rcases marks_in hz i with h | ⟨hb,hh⟩
    · exact Or.inl h
    · by_cases hw : Hits (C j) z
      · exact Or.inl (mem_base.mpr ⟨hb, C j, mem_rest.mpr ⟨j,Ne.symm ne,rfl⟩,hw⟩)
      · exact Or.inr (mem z hb hh hw)
  have := (marks_nodup n C).length_le_of_subset sub
  rw [List.length_append] at this
  unfold score at bound
  omega

theorem central (single : ShadowLaw) (overlap : OverlapLaw) (cross : CrossingLaw)
    (hsize : 2*(q-1)+3 ≤ n) (opt : Maximum q n v) (near : Near n v t C)
    (ind : Independent C) : Central n (11*(q-1)+2+t) C := by
  intro i
  have low := replacement single overlap hsize opt near i
  obtain ⟨S,_,len,mem⟩ := single n (C i) (near.1.1 i)
  obtain ⟨L,nd,sz,common⟩ := cross near.1.1 ind i
  have cover (z : Cell) (hz : z ∈ marks n C) : z ∈ base n C i ∨ z ∈ S :=
    (marks_in hz i).imp_right (mem z).mpr
  have both (z : Cell) (hz : z ∈ L) : z ∈ base n C i ∧ z ∈ S := by
    obtain ⟨hb,hh,j,ne,hj⟩ := common z hz
    exact ⟨mem_base.mpr ⟨hb,C j,mem_rest.mpr ⟨j,ne,rfl⟩,hj⟩,(mem z).mpr ⟨hb,hh⟩⟩
  have high := union_bound (marks_nodup n C) nd cover both
  unfold score at low
  have hr : radius n (C i) ≤ 11*(q-1)+2+t := by omega
  unfold radius at hr
  unfold Small
  omega

end Queens.Local
