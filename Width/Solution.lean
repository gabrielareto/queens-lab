module

public import Std

@[expose] public section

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
  if x then ⟨n - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt i.pos Nat.zero_lt_one)⟩ else i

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


/- Additional private proof for Proposition 2 of Hexagon 2612.12073v1.
   Generated by OpenAI systems. Uses the original Width11 definitions unchanged.
   No claim about asymptotic widths. -/

namespace WidthMinimum
open Width11
variable {n : Nat}

private theorem permInverse {f : Board n} (h : Legal f) :
    ∃ g : Board n, Legal g ∧ (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) := by
  have inj (i j) (e : f i = f j) : i = j :=
    Classical.byContradiction fun ne => (h i j ne).1 e
  have nd (l : List (Fin n)) (a : l.Nodup) : (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at a
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,ih a.2⟩
      intro contra
      obtain ⟨j,hj,e⟩ := List.mem_map.mp contra
      exact a.1 (inj _ _ e ▸ hj)
  have onto (i : Fin n) : ∃ j, f j = i := by
    have mem : i ∈ (List.finRange n).map f := by
      apply Classical.byContradiction
      intro hi
      have nd' := List.nodup_cons.mpr ⟨hi,nd _ (List.nodup_finRange n)⟩
      have le := nd'.length_le_of_subset (l₂:=List.finRange n)
        (fun {_} _ => List.mem_finRange _)
      simp at le; omega
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    exact ⟨j,e⟩
  obtain ⟨g,fg⟩ := Classical.skolem.mp onto
  refine ⟨g,?_,fun i => inj _ _ (fg _),fg⟩
  intro i j ne
  have d : g i ≠ g j := fun e => ne (by rw [←fg i,e,fg])
  obtain ⟨_,u,v⟩ := h _ _ d
  rw [fg,fg] at u v
  exact ⟨d,by omega,by omega⟩

private def Formula (f : Board n) (a : Fin n) (b : Fin (n+1)) (i : Fin n) :=
  (f i).val+1 = ((a.val+1)*(i.val+1)+b.val)%(n+1)

private theorem throughPoint (f : Board n) (i a : Fin n) :
    ∃ b, Formula f a b i := by
  let m := n+1
  let x := (a.val+1)*(i.val+1)
  have lt := Nat.mod_lt x (show 0<m by omega)
  let d := m + ((f i).val+1) - x%m
  refine ⟨⟨d%m,Nat.mod_lt _ (by omega)⟩,?_⟩
  change (f i).val+1 = (x+d%m)%m
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  have e : x%m + d = ((f i).val+1) + m := by unfold d; omega
  rw [e, Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold m;omega)]

private theorem shortPieces (hn : 0 < n) (f : Board n) (s : Fin n → Fin 4)
    (mono : ∀ i j, i ≤ j → s i ≤ s j)
    (pair : ∀ i j, i < j → s i = s j → i.val%2 = j.val%2 →
      j.val = i.val+2 ∧ ∃ a : Fin n, ((f i).val+1+(a.val+1)*2)%(n+1) = (f j).val+1) :
    WidthLE f 4 := by
  classical
  have each (l : Fin 4) (p : Fin 2) :
      ∃ ab : Fin n × Fin (n+1), ∀ i, s i = l → cls i = p → Formula f ab.1 ab.2 i := by
    have pos : 0 < n := hn
    let zero : Fin n := ⟨0,pos⟩
    by_cases h : ∃ i j, i < j ∧ s i = l ∧ s j = l ∧ cls i = p ∧ cls j = p
    · obtain ⟨i,j,lt,si,sj,pi,pj⟩ := h
      obtain ⟨dif,a,sol⟩ := pair i j lt (si.trans sj.symm) (congrArg Fin.val (pi.trans pj.symm))
      obtain ⟨b,e⟩ := throughPoint f i a
      refine ⟨(a,b),?_⟩
      intro z sz pz
      have eq : z = i ∨ z = j := by
        by_cases il : i < z
        · have := (pair i z il (si.trans sz.symm) (congrArg Fin.val (pi.trans pz.symm))).1
          omega
        · have lz : z < j := by omega
          have := (pair z j lz (sz.trans sj.symm) (congrArg Fin.val (pz.trans pj.symm))).1
          omega
      rcases eq with rfl | rfl
      · exact e
      · change Formula f a b z
        unfold Formula at e ⊢
        rw [←sol,e,Nat.mod_add_mod,dif,show i.val+2+1=i.val+1+2 by omega,Nat.mul_add (a.val+1) (i.val+1) 2]
        congr 1
        omega
    · by_cases hi : ∃ i, s i = l ∧ cls i = p
      · obtain ⟨i,si,pi⟩ := hi
        obtain ⟨b,e⟩ := throughPoint f i zero
        refine ⟨(zero,b),?_⟩
        intro j sj pj
        have ij : ¬ i<j := fun t => h ⟨i,j,t,si,sj,pi,pj⟩
        have ji : ¬ j<i := fun t => h ⟨j,i,t,sj,si,pj,pi⟩
        have : i = j := by omega
        subst j
        exact e
      · exact ⟨(zero,0),fun i si pi => False.elim (hi ⟨i,si,pi⟩)⟩
  let ab := fun l p => Classical.choose (each l p)
  exact ⟨s,fun l p => (ab l p).1,fun l p => (ab l p).2,mono,
    fun i => Classical.choose_spec (each (s i) (cls i)) i rfl rfl⟩

private theorem pairs (f : Board n) (hn : 3 < n) (le : n ≤ 8) : WidthLE f 4 := by
  let s := fun i : Fin n => (⟨i.val/2, by omega⟩ : Fin 4)
  apply shortPieces (by omega) f s
  · intro i j h
    change i.val / 2 ≤ j.val / 2
    omega
  · intro i j h e p
    have d : i.val/2 = j.val/2 := congrArg Fin.val e
    omega

private theorem ten (f : Board 10) (hf : Legal f) : WidthLE f 4 := by
  let s := fun i : Fin 10 => (⟨(i.val-2)/2, by omega⟩ : Fin 4)
  apply shortPieces (by decide) f s
  · intro i j h
    change (i.val-2)/2 ≤ (j.val-2)/2
    omega
  · intro i j h e p
    have d : (i.val-2)/2 = (j.val-2)/2 := congrArg Fin.val e
    have sol : ∀ x y : Fin 10, x ≠ y →
        ∃ a : Fin 10, (x.val+1+(a.val+1)*2)%11=y.val+1 := by decide
    exact ⟨by omega,sol _ _ (hf i j (by omega)).1⟩

private def Triple (f : Board 9) :=
  ∃ x y : Fin 9, x.val%2=0 ∧ y.val=x.val+2 ∧ (f x).val%2=(f y).val%2

private theorem nine (f : Board 9) (hf : Legal f) (ht : Triple f) : WidthLE f 4 := by
  obtain ⟨x,y,x0,xy,yes⟩ := ht
  let t := fun i : Fin 9 => if i.val ≤ x.val+1 then i.val/2 else (i.val-1)/2
  let s := fun i : Fin 9 => (⟨t i, by unfold t; split <;> omega⟩ : Fin 4)
  apply shortPieces (by decide) f s
  · intro i j h
    change t i ≤ t j
    unfold t
    split <;> split <;> omega
  · intro i j h e p
    have d : t i = t j := congrArg Fin.val e
    have ij : i=x ∧ j=y := by
      unfold t at d
      split at d <;> split at d <;> omega
    obtain ⟨rfl,rfl⟩ := ij
    have sol : ∀ u v : Fin 9, u ≠ v → u.val%2=v.val%2 →
        ∃ a : Fin 9, (u.val+1+(a.val+1)*2)%10=v.val+1 := by decide
    exact ⟨xy,sol _ _ (hf i j (by omega)).1 yes⟩

private theorem pattern (f : Board 9) (h : ¬ Triple f) (i : Fin 9) (ev : i.val%2=0) :
    (f i).val%2 = (if i.val%4=0 then (f 0).val%2 else 1-(f 0).val%2) := by
  have neq (x y : Fin 9) (hx : x.val%2=0) (hy : y.val=x.val+2) :
      (f x).val%2 ≠ (f y).val%2 := fun e => h ⟨x,y,hx,hy,e⟩
  have a := neq 0 2 (by decide) (by decide)
  have b := neq 2 4 (by decide) (by decide)
  have c := neq 4 6 (by decide) (by decide)
  have d := neq 6 8 (by decide) (by decide)
  have choices : ∀ z : Fin 9, z.val%2=0 → z=0 ∨ z=2 ∨ z=4 ∨ z=6 ∨ z=8 := by decide
  rcases choices i ev with rfl|rfl|rfl|rfl|rfl <;> simp +decide <;> omega

private theorem noThree (f g : Board 9) (hf : Legal f) (gf : ∀ i, g (f i) = i)
    (a : ¬ Triple f) (b : ¬ Triple g) (zero : (f 0).val%2=0) : False := by
  have restrict (i : Fin 9) (hi : i.val%4=0) : (f i).val%4 = 2*((g 0).val%2) := by
    have e := pattern f a i (by omega)
    rw [ite_eq_left hi,zero] at e
    have w := pattern g b (f i) e
    rw [gf] at w
    split at w <;> omega
  have h0 := restrict 0 (by decide)
  have h4 := restrict 4 (by decide)
  have h8 := restrict 8 (by decide)
  have c1 := hf 0 4 (by decide)
  have c2 := hf 4 8 (by decide)
  have c3 := hf 0 8 (by decide)
  simp at c1 c2 c3
  omega

private theorem needTriple (f g : Board 9) (hf : Legal f) (hg : Legal g)
    (gf : ∀ i, g (f i) = i) (fg : ∀ i, f (g i) = i) : Triple f ∨ Triple g := by
  apply Classical.byContradiction
  intro contra
  have a : ¬ Triple f := fun t => contra (.inl t)
  have b : ¬ Triple g := fun t => contra (.inr t)
  have u : (f 0).val%2 ≠ 0 := noThree f g hf gf a b
  have v : (g 0).val%2 ≠ 0 := noThree g f hg fg b a
  have restrict (i : Fin 9) (hi : i.val%4=2) : (f i).val%4 = 2 := by
    have e := pattern f a i (by omega)
    rw [ite_eq_right (by omega)] at e
    have w := pattern g b (f i) (by omega)
    rw [gf] at w
    split at w <;> omega
  have h2 := restrict 2 (by decide)
  have h6 := restrict 6 (by decide)
  have c := hf 2 6 (by decide)
  simp at c
  omega

private theorem small (f : Board n) (hf : Legal f) (hn : 3 < n) (le : n < 11) :
    ∃ h : Board n, Legal h ∧ WidthLE h 4 ∧ Generates h f := by
  have self : Generates f f := ⟨false,false,false,fun _ => rfl⟩
  rcases (show n ≤ 8 ∨ n = 9 ∨ n = 10 by omega) with s|rfl|rfl
  · exact ⟨f,hf,pairs f hn s,self⟩
  · obtain ⟨g,hg,gf,fg⟩ := permInverse hf
    rcases needTriple f g hf hg gf fg with t|t
    · exact ⟨f,hf,nine f hf t,self⟩
    · exact ⟨g,hg,nine g hg t,true,false,false,fg⟩
  · exact ⟨f,hf,ten f hf,self⟩

def good (n : Nat) := ∃ S : Board n → Prop, Fundamental S ∧ ∀ h, S h → WidthLE h 4
def fails (n : Nat) := 3 < n ∧ QIrreducible (n-1) ∧ QIrreducible n ∧ ¬ good n

theorem smaller (n : Nat) (hn : 3 < n) (le : n < 11) : good n := by
  refine ⟨fun h => Legal h ∧ WidthLE h 4,⟨fun _ h => h.1,?_⟩,fun _ h => h.2⟩
  intro f hf
  obtain ⟨h,hh,hw,gen⟩ := small f hf hn le
  exact ⟨h,⟨hh,hw⟩,gen⟩

theorem leastFailure : fails 11 ∧ ∀ n : Nat, fails n → 11 ≤ n := by
  obtain ⟨irr10,irr11,lf,bad⟩ := Width11.counterexample
  refine ⟨⟨by decide,irr10,irr11,?_⟩,?_⟩
  · rintro ⟨S,fs,bound⟩
    obtain ⟨h,hS,gen⟩ := fs.2 f lf
    exact bad h gen (bound h hS)
  · rintro n ⟨hn,_,_,fail⟩
    exact Nat.le_of_not_gt fun h => fail (smaller n hn h)

#print axioms WidthMinimum.smaller
#print axioms WidthMinimum.leastFailure
end WidthMinimum
