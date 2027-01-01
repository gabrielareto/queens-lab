module

public import Queens.Score
public import Queens.Cross
public import Queens.Shadow

@[expose] public section

/-!
Sharp transfer for the first three levels of five- and six-queen coverage.
All scores are actual unions of squares, with the centred coordinates of
Queens.Frame. The only hypotheses of the final result are finite-board tests.
-/

namespace Queens.SixBands
set_option maxRecDepth 4096
open Queens.Frame Queens.Score
open scoped Classical

variable {q n b : Nat} {C : Fin q → Cell}

private theorem split_length (L : List Cell) (p : Cell → Bool) :
    (L.filter p).length + (L.filter fun z => !(p z)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h, List.filter] <;> omega

/-- Each old queen acquires eight new cells before cross-queen overlaps. -/
private theorem rimList {x : Cell} (hb : Board n x) :
    ∃ L : List Cell, L.length ≤ 8 ∧
      ∀ z, Board (n+2) z → ¬Board n z → Hits x z → z ∈ L := by
  obtain ⟨A, nd, a, ma⟩ := Queens.Shadow.shadow hb
  obtain ⟨B, _, b', mb⟩ := Queens.Shadow.shadow (board_add_two hb)
  let p := fun z => decide (Board n z)
  refine ⟨B.filter fun z => !(p z), ?_, ?_⟩
  · have sub : A ⊆ B.filter p := by
      intro z hz
      obtain ⟨hz', hh⟩ := (ma z).mp hz
      exact List.mem_filter.mpr ⟨(mb z).mpr ⟨board_add_two hz', hh⟩, decide_eq_true hz'⟩
    have := nd.length_le_of_subset sub
    have := split_length B p
    have hr : Shadow.rad (n+2) x = Shadow.rad n x := by
      unfold Shadow.rad
      rw [lo_add_two, hi_add_two, show lo n - 1 + (hi n + 1) = lo n + hi n by omega]
    omega
  · intro z hz hn h
    exact List.mem_filter.mpr ⟨(mb z).mpr ⟨hz,h⟩,by simp [p,hn]⟩

theorem frame_upper (hc : Valid n C) : score (n+2) C ≤ score n C + 8*q := by
  obtain ⟨f,h⟩ := Classical.skolem.mp (fun i => rimList (hc.1 i))
  have len (I : List (Fin q)) : (I.flatMap f).length ≤ 8 * I.length := by
    induction I with
    | nil => simp
    | cons i I ih =>
      have := (h i).1
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have sub : marks (n+2) C ⊆ marks n C ++ (List.finRange q).flatMap f := by
    intro z hz
    obtain ⟨hz',i,hi⟩ := (mem_marks z).mp hz
    by_cases hn : Board n z
    · exact List.mem_append.mpr (.inl ((mem_marks z).mpr ⟨hn,i,hi⟩))
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange _,(h i).2 z hz' hn hi⟩))
  have hlen := len (List.finRange q)
  rw [List.length_finRange] at hlen
  have th := (marks_nodup (n+2) C).length_le_of_subset sub
  rw [List.length_append] at th
  unfold score
  omega

private def skip (i : Fin (q+1)) (j : Fin q) : Fin (q+1) :=
  if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem skip_inj (i : Fin (q+1)) (j l : Fin q) (e : skip i j = skip i l) :
    j = l := by
  unfold skip at e
  apply Fin.ext
  split at e <;> split at e <;> replace e := congrArg Fin.val e <;> simp only at e <;> omega

private theorem skip_covers (i j : Fin (q+1)) (ne : j ≠ i) :
    ∃ l : Fin q, skip i l = j := by
  by_cases h : j.val < i.val
  · exact ⟨⟨j.val,by omega⟩,by simp [skip,h]⟩
  · have h' : ¬ j.val - 1 < i.val := by omega
    refine ⟨⟨j.val - 1,by omega⟩, ?_⟩
    apply Fin.ext
    simp [skip,h']
    omega

def Upper (j n a : Nat) : Prop :=
  ∀ C : Fin j → Cell, Valid n C → Independent C → score n C ≤ a

/-- Delete any queen. Three disjoint shared cells per remaining queen
are charged to the remaining union, even if several attacks coincide. -/
theorem marginal {X : Fin (q+1) → Cell} (valid : Valid n X)
    (ind : Independent X) (i : Fin (q+1)) (upper : Upper q n b) :
    score n X + 3*q + Shadow.rad n (X i) + 3 ≤ b + 4*n := by
  let D := fun j => X (skip i j)
  have vd : Valid n D :=
    ⟨fun j => valid.1 _,fun j l h => skip_inj i j l (valid.2 _ _ h)⟩
  have id' : Independent D :=
    fun j l ne => ind _ _ (fun e => ne (skip_inj _ _ _ e))
  have hd := upper D vd id'
  obtain ⟨S,_,len,hs⟩ := Queens.Shadow.shadow (valid.1 i)
  obtain ⟨L,nd,sz,common⟩ := Queens.Cross.three valid.1 ind i
  have old {z : Cell} (hz : Board n z) {j : Fin (q+1)} (ne : j ≠ i) (hit : Hits (X j) z) :
      z ∈ marks n D := by
    obtain ⟨l,rfl⟩ := skip_covers i j ne
    exact (mem_marks z).mpr ⟨hz,l,hit⟩
  let p := fun z => decide (z ∈ marks n D)
  have lo' : L.length ≤ (S.filter p).length := by
    apply nd.length_le_of_subset
    intro z hz
    obtain ⟨bz,hh,j,ne,h⟩ := common z hz
    exact List.mem_filter.mpr ⟨(hs z).mpr ⟨bz,hh⟩,decide_eq_true (old bz ne h)⟩
  have sub : marks n X ⊆ marks n D ++ S.filter (fun z => !(p z)) := by
    intro z hz
    obtain ⟨bz,j,hh⟩ := (mem_marks z).mp hz
    rw [List.mem_append]
    by_cases h : z ∈ marks n D
    · exact .inl h
    · have e : j = i := Classical.byContradiction fun ne => h (old bz ne hh)
      subst j
      exact .inr (List.mem_filter.mpr ⟨(hs z).mpr ⟨bz,hh⟩,by simp [p,h]⟩)
  have inc := (marks_nodup n X).length_le_of_subset sub
  rw [List.length_append] at inc
  have := split_length S p
  unfold score at *
  omega

/-- The alternative to fitting on the inner board is the sharp edge inequality. -/
theorem peel {X : Fin (q+1) → Cell} (valid : Valid (n+2) X)
    (ind : Independent X) (upper : Upper q (n+2) b) :
    Valid n X ∨ score (n+2) X + 3*q + 2 ≤ b + 3*(n+2) := by
  by_cases h : ∀ i, Board n (X i)
  · exact .inl ⟨h,valid.2⟩
  obtain ⟨i,hii⟩ := Classical.not_forall.mp h
  have rad : n+1 ≤ Shadow.rad (n+2) (X i) := by
    unfold Board Square lo hi at hii
    unfold Shadow.rad lo hi
    omega
  have := marginal valid ind i upper
  exact .inr (by omega)

/-- The deletion estimate for an attacking pair applies even when the remaining
queens also attack one another. -/
theorem removeAttacker {X : Fin (q+1) → Cell} (valid : Valid n X)
    (att : ¬Independent X) (all : ∀ D : Fin q → Cell, Valid n D → score n D ≤ b) :
    score n X ≤ b + 3*(n-1) := by
  unfold Independent at att
  obtain ⟨i,hi⟩ := Classical.not_forall.mp att
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
  have ne : j ≠ i := fun e => hj (fun h => False.elim (h e.symm))
  have hit : Hits (X i) (X j) := Classical.byContradiction fun h => hj (fun _ => h)
  let D := fun l => X (skip i l)
  have vd : Valid n D :=
    ⟨fun l => valid.1 _,fun a l h => skip_inj i a l (valid.2 _ _ h)⟩
  have old {z : Cell} (hz : Board n z) {l : Fin (q+1)} (hl : l ≠ i) (hh : Hits (X l) z) :
      z ∈ marks n D := by
    obtain ⟨a,rfl⟩ := skip_covers i l hl
    exact (mem_marks z).mpr ⟨hz,a,hh⟩
  obtain ⟨L,sz,cover⟩ := Shadow.attack (valid.1 i) (valid.1 j) hit
  have sub : marks n X ⊆ marks n D ++ L := by
    intro z hz
    obtain ⟨bz,l,hh⟩ := (mem_marks z).mp hz
    rw [List.mem_append]
    by_cases h : l = i
    · subst l
      by_cases h' : Hits (X j) z
      · exact .inl (old bz ne h')
      · exact .inr (cover z bz hh h')
    · exact .inl (old bz h hh)
  have inc := (marks_nodup n X).length_le_of_subset sub
  rw [List.length_append] at inc
  have := all D vd
  unfold score at *
  omega

def B : Nat → Nat → Nat
  | 1, n => 4*n - 3
  | 2, n => 8*n - 20
  | 3, n => 12*n - 43 - n%2
  | 4, n => 16*n - 72
  | 5, n => 20*n + n%2 - 108
  | 6, n => 24*n - 158
  | _, _ => 0

def AllUpper (j n : Nat) : Prop :=
  ∀ C : Fin j → Cell, Valid n C → score n C ≤ B j n

private theorem one (n : Nat) : AllUpper 1 n := by
  intro X hx
  obtain ⟨S,_,len,mem⟩ := Shadow.shadow (hx.1 0)
  have sub : marks n X ⊆ S := by
    intro z hz
    obtain ⟨bz,i,h⟩ := (mem_marks z).mp hz
    have e : i = 0 := by omega
    subst i
    exact (mem z).mpr ⟨bz,h⟩
  have := (marks_nodup n X).length_le_of_subset sub
  simp only [score,B]
  omega

private theorem two_step {a : Nat} {P : Nat → Prop} (start : ∀ m, a ≤ m → m ≤ a+1 → P m)
    (step : ∀ m, a ≤ m → P m → P (m+2)) (hn : a ≤ n) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ a+1
    · exact start n hn h
    · have r := step (n-2) (by omega) (ih (n-2) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at r

/-- Only sides 15 and 16 of the independent upper-bound table enter here. -/
def Bases : Prop :=
  ∀ j n, 2 ≤ j → j ≤ 4 → 15 ≤ n → n ≤ 16 → Upper j n (B j n)

private theorem propagateSmall (base : Bases) (hq : 1 ≤ q) (hs : q ≤ 3)
    (prev : ∀ n, 15 ≤ n → Upper q n (B q n)) (hn : 15 ≤ n) :
    Upper (q+1) n (B (q+1) n) := by
  apply two_step (P := fun m => Upper (q+1) m (B (q+1) m)) _ _ hn
  · intro m ha hb
    exact base _ _ (by omega) (by omega) ha hb
  · intro m hm ih X valid ind
    rcases peel valid ind (prev (m+2) (by omega)) with inner | edge
    · have := frame_upper inner
      have := ih X inner ind
      have cases : q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases cases with rfl | rfl | rfl <;> simp only [B] at * <;> omega
    · have cases : q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases cases with rfl | rfl | rfl <;> simp only [B] at * <;> omega

private theorem smallAll (base : Bases) (hn : 50 ≤ n) : AllUpper 4 n := by
  have u1 : ∀ m, 15 ≤ m → Upper 1 m (B 1 m) := fun m _ D v _ => one m D v
  have u2 : ∀ m, 15 ≤ m → Upper 2 m (B 2 m) :=
    fun m h => propagateSmall base (by decide) (by decide) u1 h
  have u3 : ∀ m, 15 ≤ m → Upper 3 m (B 3 m) :=
    fun m h => propagateSmall base (by decide) (by decide) u2 h
  have u4 : Upper 4 n (B 4 n) := propagateSmall base (by decide) (by decide) u3 (by omega)
  have a2 : AllUpper 2 n := by
    intro X v
    by_cases hi : Independent X
    · exact u2 n (by omega) X v hi
    · have := removeAttacker v hi (one n)
      simp only [B] at *
      omega
  have a3 : AllUpper 3 n := by
    intro X v
    by_cases hi : Independent X
    · exact u3 n (by omega) X v hi
    · have := removeAttacker v hi a2
      simp only [B] at *
      omega
  intro X v
  by_cases hi : Independent X
  · exact u4 X v hi
  · have := removeAttacker v hi a3
    simp only [B] at *
    omega

def Box (X : Fin q → Cell) := ∀ i, Square (-5) 5 (X i)

/-- A finite input records the maximum and a location/independence test.
It need not name any particular representative or symmetry group. -/
def Anchor (j n : Nat) : Prop :=
  Maximum j n (B j n) ∧
  ∀ C : Fin j → Cell, Near n (B j n) 2 C → Independent C ∧ Box C

def Anchors : Prop := ∀ j n, (j = 5 ∨ j = 6) → (n = 48 ∨ n = 49) → Anchor j n

private theorem growth (hn : 48 ≤ n) (small : Box C) (ind : Independent C) :
    score (n+2) C = score n C + 8*q := by
  have hc : Central n 11 C := by
    intro i
    have := small i
    unfold Square at this
    unfold Small lo hi
    omega
  obtain ⟨_,nd,len,spec⟩ := fresh_count (by omega) hc ind
  exact score_by_fresh nd len spec

private theorem delta (hq : q = 4 ∨ q = 5) (hn : 48 ≤ n) :
    B (q+1) (n+2) = B (q+1) n + 8*(q+1) := by
  rcases hq with rfl | rfl <;> simp only [B] <;> omega

/-- Every new contender close enough must fit on the old board. -/
private theorem back {X : Fin (q+1) → Cell} (hq : q = 4 ∨ q = 5)
    (hn : 48 ≤ n) (lower : AllUpper q (n+2))
    (near : Near (n+2) (B (q+1) (n+2)) 2 X) :
    Valid n X ∧ Near n (B (q+1) n) 2 X := by
  obtain ⟨valid, close⟩ := near
  have hi : Independent X := by
    apply Classical.byContradiction
    intro att
    have := removeAttacker valid att lower
    rcases hq with rfl | rfl <;> simp only [B] at * <;> omega
  rcases peel valid hi (b := B q (n+2)) (fun D v _ => lower D v) with inside | edge
  · have := frame_upper inside
    have := delta hq hn
    exact ⟨inside,inside,by omega⟩
  · rcases hq with rfl | rfl <;> simp only [B] at * <;> omega

private theorem next {q n : Nat} (hq : q = 4 ∨ q = 5)
    (hn : 48 ≤ n) (lower : AllUpper q (n+2)) (a : Anchor (q+1) n) :
    Anchor (q+1) (n+2) := by
  have eq := delta hq hn
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨X,hx,he⟩ := a.1.1
    obtain ⟨ind,small⟩ := a.2 X ⟨hx,by omega⟩
    exact ⟨X, ⟨fun i => board_add_two (hx.1 i), hx.2⟩, by rw [growth hn small ind,he,eq]⟩
  · intro X hv
    by_cases h : B (q+1) (n+2) ≤ score (n+2) X + 2
    · obtain ⟨inside,_⟩ := back hq hn lower (X:=X) ⟨hv,h⟩
      have := a.1.2 X inside
      have := frame_upper inside
      omega
    · omega
  · intro X h
    exact a.2 X (back hq hn lower h).2

private theorem anchors (base : Bases) (inputs : Anchors) (hn : 48 ≤ n) :
    Anchor 5 n ∧ Anchor 6 n := by
  apply two_step (P := fun m => Anchor 5 m ∧ Anchor 6 m) _ _ hn
  · intro m ha hb
    exact ⟨inputs _ _ (.inl rfl) (by omega), inputs _ _ (.inr rfl) (by omega)⟩
  · intro m hm ih
    have a5 := next (q:=4) (.inl rfl) hm (smallAll base (by omega)) ih.1
    exact ⟨a5, next (q:=5) (.inr rfl) hm a5.1.2 ih.2⟩

private theorem levels (hq : q = 4 ∨ q = 5) (hn : 48 ≤ n) (lower : AllUpper q (n+2))
    (a : Anchor (q+1) n) (j : Nat) (hj : j ≤ 2) (X : Fin (q+1) → Cell) :
    Level n (B (q+1) n) j X ↔ Level (n+2) (B (q+1) (n+2)) j X := by
  have eq := delta hq hn
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨ind,small⟩ := a.2 X ⟨hv,by omega⟩
    have := growth hn small ind
    exact ⟨⟨fun i => board_add_two (hv.1 i),hv.2⟩, by omega⟩
  · rintro ⟨hv,he⟩
    obtain ⟨inside,old⟩ := back hq hn lower (X:=X) ⟨hv,by omega⟩
    obtain ⟨ind,small⟩ := a.2 X old
    have := growth hn small ind
    exact ⟨inside,by omega⟩

/-- With the stated finite inputs, both unrestricted maxima equal B, all
near-winners are independent and central, and every level 0,1,2 agrees
pointwise in centred coordinates between sides n and n+2 for n ≥ 48. -/
theorem sharp_tail (base : Bases) (inputs : Anchors) (hq : q = 5 ∨ q = 6) (hn : 48 ≤ n) :
    Anchor q n ∧ (∀ j, j ≤ 2 → ∀ X : Fin q → Cell,
      Level n (B q n) j X ↔ Level (n+2) (B q (n+2)) j X) := by
  obtain ⟨a5,a6⟩ := anchors base inputs hn
  rcases hq with rfl | rfl
  · exact ⟨a5, levels (q:=4) (.inl rfl) hn (smallAll base (by omega)) a5⟩
  · have a := (anchors (n:=n+2) base inputs (by omega)).1
    exact ⟨a6, levels (q:=5) (.inr rfl) hn a.1.2 a6⟩

#print axioms sharp_tail
end Queens.SixBands
