module

public import Std

@[expose] public section

/-!
# Four free squares in a central rectangle

The replacement lemma of `results/thresholds/thresholds.tex`.  We allow a list
of queens anywhere in the integer lattice, even with repetitions.
-/

namespace Queens.Perimeter

/-- Twice either coordinate of the board centre. -/
def epsilon (n : Nat) : Int := if n % 2 = 0 then 1 else 0

/-- The lower endpoint equals `-⌊(n-1)/2⌋` for positive sides. At side
zero the chosen formula gives the empty interval. -/
def OnBoard (n : Nat) (z : Int × Int) : Prop :=
  let a := (n : Int) / 2 + 1 - n
  let b := (n : Int) / 2
  a ≤ z.1 ∧ z.1 ≤ b ∧ a ≤ z.2 ∧ z.2 ≤ b

/-- Twice the infinity distance to the centre is at most `2m + 2`. -/
def Central (n m : Nat) (z : Int × Int) : Prop :=
  (2 * z.1 - epsilon n).natAbs ≤ 2 * m + 2 ∧
  (2 * z.2 - epsilon n).natAbs ≤ 2 * m + 2

/-- Closed coverage, including the queen's own cell. -/
def Attacks (w z : Int × Int) : Prop :=
  w.1 = z.1 ∨ w.2 = z.2 ∨ w.1 - w.2 = z.1 - z.2 ∨ w.1 + w.2 = z.1 + z.2

theorem central_onBoard {n m : Nat} {z : Int × Int}
    (hn : 2 * m + 3 ≤ n) (hz : Central n m z) : OnBoard n z := by
  unfold Central epsilon at hz
  unfold OnBoard
  split at hz <;> omega

/-- Deleting all entries of a forbidden list from distinct candidates
loses at most the length of that list. Repetitions in the forbidden list
only weaken the estimate. -/
private theorem avoid {α : Type} [DecidableEq α] (bad xs : List α) (hx : xs.Nodup) :
    ∃ ys : List α, ys.Nodup ∧ xs.length ≤ ys.length + bad.length ∧
      ∀ a ∈ ys, a ∈ xs ∧ a ∉ bad := by
  induction bad generalizing xs with
  | nil => exact ⟨xs, hx, Nat.le_refl _, fun _ ha => ⟨ha, List.not_mem_nil⟩⟩
  | cons b bs ih =>
    obtain ⟨ys, hy, hlen, hmem⟩ := ih (xs.erase b) (hx.erase b)
    refine ⟨ys, hy, ?_, ?_⟩
    · have h := List.length_erase (l := xs) (a := b)
      rw [List.length_cons]
      split at h <;> omega
    · intro a ha
      obtain ⟨ha', habs⟩ := hmem a ha
      obtain ⟨hab, hax⟩ := hx.mem_erase_iff.mp ha'
      exact ⟨hax, by simp [hab, habs]⟩

private theorem nodup_image {α β : Type} {xs : List α} {f : α → β}
    (hx : xs.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (hinj _ _ eq)) hx

/-- Each coordinate is chosen from the same interval `[-m, m+1]` on
both parities. It has `2m+2` elements and fits the required radius. -/
private theorem empty_axis (P : List (Int × Int)) (coord : Int × Int → Int) :
    ∃ xs : List Int, xs.Nodup ∧ P.length + 2 ≤ xs.length ∧
      ∀ a ∈ xs, (-(P.length : Int) ≤ a ∧ a ≤ (P.length : Int) + 1) ∧
        ∀ w ∈ P, coord w ≠ a := by
  let base := (List.range (2 * P.length + 2)).map (fun i : Nat => (i : Int) - P.length)
  have hbase : base.Nodup := by
    apply nodup_image List.nodup_range
    intro i j h
    omega
  obtain ⟨xs, hx, hlen, hmem⟩ := avoid (P.map coord) base hbase
  refine ⟨xs, hx, ?_, ?_⟩
  · simp only [base, List.length_map, List.length_range] at hlen
    omega
  · intro a ha
    obtain ⟨ha', hfree⟩ := hmem a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha'
    refine ⟨?_, fun w hw he => hfree (List.mem_map.mpr ⟨w, hw, he⟩)⟩
    have := List.mem_range.mp hi
    omega

private theorem endpoints {xs : List Int} (hx : xs.Nodup) (hlen : 2 ≤ xs.length) :
    ∃ l r, l ∈ xs ∧ r ∈ xs ∧ l < r ∧ ∀ x ∈ xs, l ≤ x ∧ x ≤ r := by
  have hn : xs ≠ [] := List.length_pos_iff.mp (by omega)
  let l := xs.min hn
  let r := xs.max hn
  have hbounds : ∀ x ∈ xs, l ≤ x ∧ x ≤ r :=
    fun _ h => ⟨List.min_le_of_mem h, List.le_max_of_mem h⟩
  refine ⟨l, r, List.min_mem hn, List.max_mem hn, ?_, hbounds⟩
  by_cases h : l < r
  · exact h
  have hs : xs ⊆ [l] := by
    intro x hmem
    have := hbounds x hmem
    exact List.mem_singleton.mpr (by omega)
  have := hx.length_le_of_subset hs
  simp at this
  omega

/-- One candidate for each end of each of the two diagonals. They may
coincide at a corner or fall outside the rectangle. -/
private def hits (l r b t : Int) (w : Int × Int) : List (Int × Int) :=
  let d := w.1 - w.2
  let s := w.1 + w.2
  let x₁ := max l (d + b)
  let x₂ := min r (d + t)
  let x₃ := max l (s - t)
  let x₄ := min r (s - b)
  [(x₁, x₁ - d), (x₂, x₂ - d), (x₃, s - x₃), (x₄, s - x₄)]

private theorem hits_length (l r b t : Int) (P : List (Int × Int)) :
    (P.flatMap (hits l r b t)).length = 4 * P.length := by
  induction P with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : (hits l r b t w).length = 4 := rfl
    omega

/-- The diagonal through a boundary square must use one of the computed
endpoints, regardless of spacing between selected rows and columns. -/
private theorem mem_hits {l r b t : Int} {z w : Int × Int}
    (hx : l ≤ z.1 ∧ z.1 ≤ r) (hy : b ≤ z.2 ∧ z.2 ≤ t)
    (hedge : z.1 = l ∨ z.1 = r ∨ z.2 = b ∨ z.2 = t)
    (hd : w.1 - w.2 = z.1 - z.2 ∨ w.1 + w.2 = z.1 + z.2) :
    z ∈ hits l r b t w := by
  rcases z with ⟨x, y⟩
  simp only [hits, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
  rcases hd with hd | hd
  · suffices h : x = max l (w.1 - w.2 + b) ∨ x = min r (w.1 - w.2 + t) by
      rcases h with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr (Or.inl ⟨h, by omega⟩)
    omega
  · suffices h : x = max l (w.1 + w.2 - t) ∨ x = min r (w.1 + w.2 - b) by
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))
    omega

/-- Include the four corners only on the vertical sides. -/
private theorem boundary {xs ys : List Int} {l r b t : Int}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hl : l ∈ xs) (hr : r ∈ xs) (hlr : l < r)
    (hb : b ∈ ys) (ht : t ∈ ys) (hbt : b < t) :
    ∃ B : List (Int × Int), B.Nodup ∧ B.length + 4 = 2 * xs.length + 2 * ys.length ∧
      ∀ z ∈ B, z.1 ∈ xs ∧ z.2 ∈ ys ∧ (z.1 = l ∨ z.1 = r ∨ z.2 = b ∨ z.2 = t) := by
  let mid := (xs.erase l).erase r
  let vert := ys.map (fun y => (l, y)) ++ ys.map (fun y => (r, y))
  let horiz := mid.map (fun x => (x, b)) ++ mid.map (fun x => (x, t))
  have hr' : r ∈ xs.erase l := hx.mem_erase_iff.mpr ⟨by omega, hr⟩
  have hm : mid.Nodup := (hx.erase l).erase r
  have hmid {x : Int} (h : x ∈ mid) : x ≠ l ∧ x ≠ r ∧ x ∈ xs := by
    obtain ⟨hxr, hx'⟩ := (hx.erase l).mem_erase_iff.mp h
    obtain ⟨hxl, hxs⟩ := hx.mem_erase_iff.mp hx'
    exact ⟨hxl, hxr, hxs⟩
  have hv : vert.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_image hy ?_, nodup_image hy ?_, ?_⟩
    · simp
    · simp
    · intro a ha c hc
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      simp [Int.ne_of_lt hlr]
  have hh : horiz.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_image hm ?_, nodup_image hm ?_, ?_⟩
    · simp
    · simp
    · intro a ha c hc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      simp [Int.ne_of_lt hbt]
  have hvx {z : Int × Int} (hz : z ∈ vert) : (z.1 = l ∨ z.1 = r) ∧ z.2 ∈ ys := by
    rcases List.mem_append.mp hz with h | h <;> obtain ⟨y, hy', rfl⟩ := List.mem_map.mp h
    · exact ⟨Or.inl rfl, hy'⟩
    · exact ⟨Or.inr rfl, hy'⟩
  have hhy {z : Int × Int} (hz : z ∈ horiz) : z.1 ∈ mid ∧ (z.2 = b ∨ z.2 = t) := by
    rcases List.mem_append.mp hz with h | h <;> obtain ⟨x, hx', rfl⟩ := List.mem_map.mp h
    · exact ⟨hx', Or.inl rfl⟩
    · exact ⟨hx', Or.inr rfl⟩
  refine ⟨vert ++ horiz, List.nodup_append.mpr ⟨hv, hh, ?_⟩, ?_, ?_⟩
  · intro a ha c hc he
    subst c
    obtain ⟨hnl, hnr, _⟩ := hmid (hhy hc).1
    exact (hvx ha).1.elim hnl hnr
  · simp only [vert, horiz, mid, List.length_append, List.length_map,
      List.length_erase_of_mem hr', List.length_erase_of_mem hl]
    have := List.length_pos_iff_exists_mem.mpr ⟨r, hr'⟩
    rw [List.length_erase_of_mem hl] at this
    omega
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨he, hzy⟩ := hvx h
      rcases he with he | he
      · exact ⟨he.symm ▸ hl, hzy, Or.inl he⟩
      · exact ⟨he.symm ▸ hr, hzy, Or.inr (Or.inl he)⟩
    · obtain ⟨hzm, he⟩ := hhy h
      refine ⟨(hmid hzm).2.2, ?_, Or.inr (Or.inr he)⟩
      rcases he with he | he
      · exact he.symm ▸ hb
      · exact he.symm ▸ ht

/-- Lemma 2. At least four different squares within doubled radius
`2 * P.length + 2` are uncovered. The size condition makes the entire region
part of the board (`central_onBoard`). -/
theorem four_free (P : List (Int × Int)) (n : Nat) (hn : 2 * P.length + 3 ≤ n) :
    ∃ L : List (Int × Int), L.Nodup ∧ 4 ≤ L.length ∧
      ∀ z ∈ L, OnBoard n z ∧ Central n P.length z ∧ ∀ w ∈ P, ¬Attacks w z := by
  obtain ⟨xs, hx, hlenx, hmemx⟩ := empty_axis P Prod.fst
  obtain ⟨ys, hy, hleny, hmemy⟩ := empty_axis P Prod.snd
  obtain ⟨l, r, hl, hr, hlr, xbounds⟩ := endpoints hx (by omega)
  obtain ⟨b, t, hb, ht, hbt, ybounds⟩ := endpoints hy (by omega)
  obtain ⟨B, hB, hlenB, edges⟩ := boundary hx hy hl hr hlr hb ht hbt
  obtain ⟨L, hL, hlenL, free⟩ := avoid (P.flatMap (hits l r b t)) B hB
  refine ⟨L, hL, ?_, ?_⟩
  · rw [hits_length] at hlenL
    omega
  · intro z hz
    obtain ⟨hzB, hsafe⟩ := free z hz
    obtain ⟨hzx, hzy, hedge⟩ := edges z hzB
    obtain ⟨hcx, hfreeX⟩ := hmemx z.1 hzx
    obtain ⟨hcy, hfreeY⟩ := hmemy z.2 hzy
    have hc : Central n P.length z := by
      unfold Central epsilon
      split <;> omega
    refine ⟨central_onBoard hn hc, hc, ?_⟩
    intro w hw h
    rcases h with he | he | hd
    · exact hfreeX w hw he
    · exact hfreeY w hw he
    · exact hsafe (List.mem_flatMap.mpr
        ⟨w, hw, mem_hits (xbounds _ hzx) (ybounds _ hzy) hedge hd⟩)

/-- One available replacement, with the same radius bound. -/
theorem exists_free (P : List (Int × Int)) (n : Nat) (hn : 2 * P.length + 3 ≤ n) :
    ∃ z, Central n P.length z ∧ ∀ w ∈ P, ¬Attacks w z := by
  obtain ⟨L, _, hlen, hmem⟩ := four_free P n hn
  obtain ⟨z, hz⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
  exact ⟨z, (hmem z hz).2⟩

end Queens.Perimeter
