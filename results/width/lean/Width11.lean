import Std

/-!
A finite counterexample to D. Mikhailovskii, arXiv:1805.07329v1, Conjecture 3.4.
Coordinates are stored in Fin n (zero-based). The affine equation restores the
one-based arguments and values of Definition 1.3. Finite decision checks use kernel-verified reduction.
-/

namespace Width11

abbrev Board (n : Nat) := Fin n → Fin n

/-- Injective rows, distinct sums and distinct differences, on an ordinary board.
An injection from Fin n to itself is a permutation. -/
abbrev Legal {n : Nat} (f : Board n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    f i ≠ f j ∧ i.val + (f i).val ≠ j.val + (f j).val ∧
    i.val + (f j).val ≠ j.val + (f i).val

/-- Definition 2.2 in zero-based coordinates, allowing different outer boards.
Taking all A j equal recovers ordinary composition (Definition 2.1). -/
def Composite (n : Nat) (generalized : Bool) : Prop :=
  ∃ (m k : Nat), 1 < m ∧ 1 < k ∧ m*k = n ∧
    ∃ (A : Fin k → Board m) (B : Board k) (C : Board n),
      (∀ j, Legal (A j)) ∧ Legal B ∧ Legal C ∧
      (generalized = true ∨ ∀ j l : Fin k, A j = A l) ∧
      ∀ (i : Fin m) (j : Fin k), ∃ x : Fin n,
        x.val = k*i.val + j.val ∧ (C x).val = k*((A j) i).val + (B j).val

def QIrreducible (n : Nat) := ¬ Composite n false

theorem noTwo (f : Board 2) : ¬ Legal f := by
  intro h
  have hh := h 0 1 (by decide)
  have z : (0 : Fin 2).val = 0 := rfl
  have o : (1 : Fin 2).val = 1 := rfl
  omega

theorem smallFactors (m k : Nat) (hm : 1 < m) (hk : 1 < k)
    (h : m*k = 10 ∨ m*k = 11) : m = 2 ∨ k = 2 := by
  have bm := Nat.mul_le_mul_right m hk
  have bk := Nat.mul_le_mul_right k hm
  rw [Nat.mul_comm k m] at bm
  have hm' : m < 12 := by omega
  have hk' : k < 12 := by omega
  have test : ∀ a b : Fin 12, 1 < a.val → 1 < b.val →
      (a.val*b.val = 10 ∨ a.val*b.val = 11) → a.val = 2 ∨ b.val = 2 := by decide
  exact test ⟨m, hm'⟩ ⟨k, hk'⟩ hm hk h

theorem irreducible {n : Nat} (h : n = 10 ∨ n = 11) (generalized : Bool) :
    ¬ Composite n generalized := by
  rintro ⟨m, k, hm, hk, rfl, A, B, _, hA, hB, _⟩
  rcases smallFactors m k hm hk h with rfl | rfl
  · exact noTwo (A ⟨0, by omega⟩) (hA _)
  · exact noTwo B hB

/-- Index classes 0,1 correspond respectively to odd and even paper indices. -/
def cls {n : Nat} (i : Fin n) : Fin 2 := Fin.ofNat 2 i.val

/-- The nonempty fibers of a nondecreasing label map are
consecutive intervals. Skipping labels permits fewer than r pieces. Coefficients
are indexed by both the piece and the parity class. -/
def Fits {n r : Nat} (f : Board n) (s : Fin n → Fin r)
    (a : Fin r → Fin 2 → Fin n) (b : Fin r → Fin 2 → Fin (n+1)) : Prop :=
  (∀ i j, i ≤ j → s i ≤ s j) ∧
  ∀ i, (f i).val + 1 =
    ((a (s i) (cls i)).val.succ * (i.val+1) + (b (s i) (cls i)).val) % (n+1)

def WidthLE {n : Nat} (f : Board n) (r : Nat) : Prop :=
  ∃ s a b, Fits (r := r) f s a b

def mirror {n : Nat} (x : Bool) (i : Fin n) : Fin n :=
  if x then ⟨n - 1 - i.val, by omega⟩ else i

theorem mirror_twice {n : Nat} (x : Bool) (i : Fin n) :
    mirror x (mirror x i) = i := by
  cases x
  · rfl
  · apply Fin.ext
    simp only [mirror, ite_true]
    omega

/-- Coordinate interchange followed by independent coordinate reflections.
This is the graph image from h to f, in the generation direction of Def. 3.3. -/
def Generates {n : Nat} (h f : Board n) : Prop :=
  ∃ t x y : Bool, ∀ i,
    if t then f (mirror x (h i)) = mirror y i
    else f (mirror x i) = mirror y (h i)

def Fundamental {n : Nat} (S : Board n → Prop) : Prop :=
  (∀ h, S h → Legal h) ∧ (∀ f, Legal f → ∃ h, S h ∧ Generates h f)

def Conjecture34 : Prop :=
  ∀ n : Nat, n > 3 → QIrreducible (n-1) → QIrreducible n →
    ∃ S : Board n → Prop, Fundamental S ∧ ∀ h, S h → WidthLE h 4

def f : Board 11 := fun i => [4,2,7,5,10,1,9,6,8,3,0].get i
def g : Board 11 := fun i => [10,5,1,9,0,3,7,2,8,6,4].get i

theorem legal_f : Legal f := by decide
theorem inverse : ∀ i, g (f i) = i ∧ f (g i) = i := by decide

def orient (t x y : Bool) : Board 11 := fun i =>
  if t then mirror x (g (mirror y i)) else mirror y (f (mirror x i))

theorem orient_legal : ∀ t x y : Bool, Legal (orient t x y) := by
  decide +kernel

theorem orient_generates (t x y : Bool) : Generates (orient t x y) f := by
  refine ⟨t, x, y, ?_⟩
  revert t x y
  decide

theorem from_orbit (h : Board 11) (H : Generates h f) :
    ∃ t x y, h = orient t x y := by
  obtain ⟨t, x, y, e⟩ := H
  refine ⟨t, x, y, ?_⟩
  funext i
  specialize e i
  cases t
  · change f (mirror x i) = mirror y (h i) at e
    change h i = mirror y (f (mirror x i))
    rw [e, mirror_twice]
  · change f (mirror x (h i)) = mirror y i at e
    change h i = mirror x (g (mirror y i))
    rw [← e, (inverse _).1, mirror_twice]

/-- For even modulus, equal coefficients on equal input parities imply
equal output parities. -/
theorem affine_parity (N a b i j : Nat) (he : 2 ∣ N) (h : i%2 = j%2) :
    ((a*(i+1)+b)%N)%2 = ((a*(j+1)+b)%N)%2 := by
  rw [Nat.mod_mod_of_dvd _ he, Nat.mod_mod_of_dvd _ he,
      Nat.add_mod, Nat.add_mod (a*(j+1)), Nat.mul_mod, Nat.mul_mod a (j+1),
      Nat.add_mod i 1 2, Nat.add_mod j 1 2, h]

theorem cut {r : Nat} {h : Board 11} {s : Fin 11 → Fin r}
    {a : Fin r → Fin 2 → Fin 11} {b : Fin r → Fin 2 → Fin 12}
    (H : Fits h s a b) {i j : Fin 11} (p : cls i = cls j)
    (q : ((h i).val+1)%2 ≠ ((h j).val+1)%2) : s i ≠ s j := by
  intro e
  apply q
  rw [H.2 i, H.2 j, e, p]
  exact affine_parity 12 _ _ _ _ (by decide) (congrArg Fin.val p)

/-- The five marked odd arguments are 1,3,5,7,9, possibly in reverse order. -/
def mark (d : Bool) (k : Fin 5) : Fin 11 :=
  mirror d ⟨2*k.val, by omega⟩

abbrev Alternates (h : Board 11) (d : Bool) : Prop :=
  ∀ k : Fin 4,
    ((h (mark d k.castSucc)).val+1)%2 ≠ ((h (mark d k.succ)).val+1)%2

theorem alternating : ∀ t x y : Bool, Alternates (orient t x y) (if t then y else x) := by
  decide

theorem lower (h : Board 11) (d : Bool) (H : Alternates h d)
    {r : Nat} (hw : WidthLE h r) : 5 ≤ r := by
  obtain ⟨s,a,b,E⟩ := hw
  have P : ∀ k : Fin 4, s (mark d k.castSucc) ≠ s (mark d k.succ) := by
    intro k
    exact cut E (by clear H; revert k d; decide) (H k)
  have e0 : s (mark d 0) ≠ s (mark d 1) := P 0
  have e1 : s (mark d 1) ≠ s (mark d 2) := P 1
  have e2 : s (mark d 2) ≠ s (mark d 3) := P 2
  have e3 : s (mark d 3) ≠ s (mark d 4) := P 3
  cases d
  · have u0 := E.1 (mark false 0) (mark false 1) (by decide)
    have u1 := E.1 (mark false 1) (mark false 2) (by decide)
    have u2 := E.1 (mark false 2) (mark false 3) (by decide)
    have u3 := E.1 (mark false 3) (mark false 4) (by decide)
    omega
  · have u0 := E.1 (mark true 1) (mark true 0) (by decide)
    have u1 := E.1 (mark true 2) (mark true 1) (by decide)
    have u2 := E.1 (mark true 3) (mark true 2) (by decide)
    have u3 := E.1 (mark true 4) (mark true 3) (by decide)
    omega

/- Explicit interpolation for a 2+2+2+2+3 partition or its reversal. -/
def label (d : Bool) (i : Fin 11) : Fin 5 :=
  let v := min ((mirror d i).val / 2) 4
  ⟨if d then 4-v else v, by split <;> omega⟩

def anchor (d : Bool) (l : Fin 5) (p : Fin 2) : Fin 11 :=
  let v := if d then 4-l.val else l.val
  mirror d ⟨2*v+p.val, by unfold v; split <;> omega⟩

/-- Stored slope is a-1. Only the three-point piece has a repeated class. -/
def slope (h : Board 11) (d : Bool) (l : Fin 5) (p : Fin 2) : Fin 11 :=
  if l = label d (mirror d 8) ∧ p.val = 0 then
    let u := if d then 0 else 8
    let v := if d then 2 else 10
    Fin.ofNat 11 (((h v).val + 12 - (h u).val) % 12 / 2 - 1)
  else 0

def intercept (h : Board 11) (d : Bool) (l : Fin 5) (p : Fin 2) : Fin 12 :=
  let z := anchor d l p
  let a := (slope h d l p).val+1
  Fin.ofNat 12 ((h z).val+1+12 - (a*(z.val+1))%12)

theorem upper (t x y : Bool) : WidthLE (orient t x y) 5 := by
  let h := orient t x y
  let d := if t then y else x
  refine ⟨label d, slope h d, intercept h d, ?_⟩
  unfold Fits
  dsimp only [h, d]
  revert t x y
  decide +kernel

theorem exact_width : ∀ t x y : Bool,
    Legal (orient t x y) ∧ Generates (orient t x y) f ∧
    WidthLE (orient t x y) 5 ∧ (∀ r, WidthLE (orient t x y) r → 5 ≤ r) := by
  intro t x y
  exact ⟨orient_legal t x y, orient_generates t x y, upper t x y,
    fun _ => lower _ _ (alternating t x y)⟩

theorem counterexample :
    QIrreducible 10 ∧ QIrreducible 11 ∧ Legal f ∧
    ∀ h, Generates h f → ¬ WidthLE h 4 := by
  refine ⟨irreducible (.inl rfl) false, irreducible (.inr rfl) false, legal_f, ?_⟩
  intro h gen hw
  obtain ⟨t,x,y,rfl⟩ := from_orbit h gen
  have := (exact_width t x y).2.2.2 4 hw
  omega

theorem refutation : ¬ Conjecture34 := by
  intro H
  obtain ⟨q10,q11,lf,bad⟩ := counterexample
  obtain ⟨S, fund, bound⟩ := H 11 (by decide) q10 q11
  obtain ⟨h, mem, gen⟩ := fund.2 f lf
  exact bad h gen (bound h mem)

#print axioms Width11.exact_width
#print axioms Width11.counterexample
#print axioms Width11.refutation

end Width11
