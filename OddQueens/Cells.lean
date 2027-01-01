module

public import OddQueens.Frame
public import OddQueens.Triangles

@[expose] public section

/-!
The four-cut primitive for the ordinary (non-toroidal) board. The ambient
square is enlarged to side 2*n so that sum levels below 2*n are uncut
when either coordinate is translated. All counts in finite differences
are signed integers. Only actual cardinalities enter Coexist.
-/
open Finset OddQueens.Model
namespace Ordinary
abbrev Point := ℕ × ℕ
def grid (n : ℕ) := (range (2*n)) ×ˢ (range (2*n))
def X (p : Point) : ℤ := p.1
def Y (p : Point) : ℤ := p.2
def Z (p : Point) := X p + Y p
def D (p : Point) := Y p - X p

def corner (a b s d : ℤ) := (Slice.count (d+a-b) (s-a-b).toNat : ℤ)
def region (n : ℕ) (a b s d : ℤ) :=
  (grid n).filter (fun p => a ≤ X p ∧ b ≤ Y p ∧ Z p < s ∧ D p < d)
def level (a b : ℤ) (p : Point) := (Z p - a - b).toNat

variable {n : ℕ} {a b s d : ℤ}

lemma in_region {p : Point} :
    p ∈ region n a b s d ↔ p.1 < 2*n ∧ p.2 < 2*n ∧
    a ≤ X p ∧ b ≤ Y p ∧ Z p < s ∧ D p < d := by
  simp only [region,grid,mem_filter,mem_product,mem_range,and_assoc]

lemma level_card (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ 2*(n:ℤ))
    (d : ℤ) (i : ℕ) (hi : i < (s-a-b).toNat) :
    ((region n a b s d).filter (fun p => level a b p = i)).card =
    Slice.width i (d+a-b) := by
  rw [← card_range (Slice.width i (d+a-b))]
  apply card_bij (fun p _ => (Y p-b).toNat)
  · intro p hp
    rw [mem_filter,in_region] at hp
    rw [mem_range,Slice.member]
    unfold level Z D X Y at *
    omega
  · intro p hp q hq h
    rw [mem_filter,in_region] at hp hq
    unfold level Z D X Y at *
    apply Prod.ext <;> omega
  · intro y hy
    rw [mem_range,Slice.member] at hy
    refine ⟨((a+i-y).toNat,(b+y).toNat),?_,?_⟩
    · rw [mem_filter,in_region]
      simp only [level,Z,D,X,Y]
      omega
    · simp only [Y]
      omega

lemma sum_width (d : ℤ) (m : ℕ) :
    (∑ i ∈ range m, Slice.width i d) = Slice.count d m := by
  induction m with
  | zero => simp [Slice.count]
  | succ m ih => rw [sum_range_succ,ih,Slice.count]

theorem corner_card (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ 2*(n:ℤ)) (d : ℤ) :
    ((region n a b s d).card : ℤ) = corner a b s d := by
  have hf : Set.MapsTo (level a b) (↑(region n a b s d)) (↑(range (s-a-b).toNat)) := by
    intro p hp
    change p ∈ region n a b s d at hp
    rw [in_region] at hp
    change level a b p ∈ range (s-a-b).toNat
    rw [mem_range]
    unfold level Z D X Y at *
    omega
  unfold corner
  congr 1
  rw [card_eq_sum_card_fiberwise hf,← sum_width]
  exact sum_congr rfl fun i hi => level_card ha hb hs d i (mem_range.mp hi)

/-- Count a predicate on the enlarged square. -/
noncomputable def points (n : ℕ) (P : Point → Prop) : Finset Point := by
  classical
  exact (grid n).filter P

noncomputable def mass (n : ℕ) (P : Point → Prop) : ℤ := (points n P).card

lemma in_points {P : Point → Prop} {p : Point} :
    p ∈ points n P ↔ p.1 < 2*n ∧ p.2 < 2*n ∧ P p := by
  classical
  simp only [points,grid,mem_product,mem_range,mem_filter,and_assoc]

lemma split (n : ℕ) (P Q R : Point → Prop)
    (h : ∀ p, P p ↔ Q p ∨ R p) (e : ∀ p, Q p → R p → False) :
    mass n P = mass n Q + mass n R := by
  have eq : points n P = points n Q ∪ points n R := by
    ext p
    rw [mem_union,in_points,in_points,in_points,h]
    tauto
  have hd : Disjoint (points n Q) (points n R) := by
    rw [disjoint_left]
    intro p hp hq
    exact e p (in_points.mp hp).2.2 (in_points.mp hq).2.2
  unfold mass
  rw [eq,card_union_of_disjoint hd,Nat.cast_add]

lemma cut (n : ℕ) (P Q R : Point → Prop)
    (h : ∀ p, Q p ↔ P p ∨ R p) (e : ∀ p, P p → R p → False) :
    mass n P = mass n Q - mass n R :=
  by rw [split n Q P R h e, add_sub_cancel_right]

def diff (a b s l r : ℤ) := corner a b s r - corner a b s l
def vert (a b c s l r : ℤ) := diff a b s l r - diff a c s l r
def rect (a f b c s l r : ℤ) := vert a b c s l r - vert f b c s l r
def block (a f b c s t l r : ℤ) := rect a f b c t l r - rect a f b c s l r

lemma mass_corner (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ 2*(n:ℤ)) (d : ℤ) :
    mass n (fun p => a ≤ X p ∧ b ≤ Y p ∧ Z p < s ∧ D p < d) = corner a b s d := by
  rw [← corner_card ha hb hs d]
  unfold mass
  have h : points n (fun p => a ≤ X p ∧ b ≤ Y p ∧ Z p < s ∧ D p < d) =
      region n a b s d := by
    ext p
    rw [in_points,in_region]
  rw [h]

variable {f c t l r : ℤ}

lemma mass_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ 2*(n:ℤ)) (hr : l ≤ r) :
    mass n (fun p => a ≤ X p ∧ b ≤ Y p ∧ Z p < s ∧ l ≤ D p ∧ D p < r) =
    diff a b s l r := by
  rw [diff,← mass_corner ha hb hs r,← mass_corner ha hb hs l]
  apply cut <;> intros <;> omega

lemma mass_vert (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : b ≤ c)
    (hs : s ≤ 2*(n:ℤ)) (hr : l ≤ r) :
    mass n (fun p => a ≤ X p ∧ (b ≤ Y p ∧ Y p < c) ∧ Z p < s ∧ l ≤ D p ∧ D p < r) =
    vert a b c s l r := by
  rw [vert,← mass_diff ha hb hs hr,← mass_diff ha (hb.trans hc) hs hr]
  apply cut <;> intros <;> omega

lemma mass_rect (ha : 0 ≤ a) (hf : a ≤ f) (hb : 0 ≤ b) (hc : b ≤ c)
    (hs : s ≤ 2*(n:ℤ)) (hr : l ≤ r) :
    mass n (fun p => (a ≤ X p ∧ X p < f) ∧ (b ≤ Y p ∧ Y p < c) ∧ Z p < s ∧
        l ≤ D p ∧ D p < r) = rect a f b c s l r := by
  rw [rect,← mass_vert ha hb hc hs hr,← mass_vert (ha.trans hf) hb hc hs hr]
  apply cut <;> intros <;> omega

theorem mass_block (ha : 0 ≤ a) (hf : a ≤ f) (hb : 0 ≤ b) (hc : b ≤ c)
    (hst : s ≤ t) (ht : t ≤ 2*(n:ℤ)) (hr : l ≤ r) :
    mass n (fun p => (a ≤ X p ∧ X p < f) ∧ (b ≤ Y p ∧ Y p < c) ∧
        (s ≤ Z p ∧ Z p < t) ∧ l ≤ D p ∧ D p < r) = block a f b c s t l r := by
  rw [block,← mass_rect ha hf hb hc ht hr,← mass_rect ha hf hb hc (hst.trans ht) hr]
  apply cut <;> intros <;> omega
end Ordinary

/-! Assemblies of six disjoint rectangles with diagonal restrictions.
The axes and the two diagonal families are those of Davies III, (5.3).
Repeated cuts are allowed. The two quotas refer to a single placement. -/
open Finset OddQueens.Model
namespace Ordinary
structure Cuts where
  H : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  S : ℤ
  L : ℤ
  I : ℤ
  J : ℤ
  K : ℤ
  R : ℤ
structure Ordered (n : ℕ) (c : Cuts) : Prop where
  row : 0 ≤ c.H ∧ c.H ≤ n
  col : 0 ≤ c.A ∧ c.A ≤ c.B ∧ c.B ≤ c.C ∧ c.C ≤ n
  sums : 0 ≤ c.S ∧ c.S ≤ 2*(n:ℤ)
  diffs : -(n:ℤ) ≤ c.L ∧ c.L ≤ c.I ∧ c.I ≤ c.J ∧ c.J ≤ c.K ∧ c.K ≤ c.R ∧ c.R ≤ n

def band (a b x : ℤ) := a ≤ x ∧ x < b
def three (l r i j k m x : ℤ) := band l r x ∨ band i j x ∨ band k m x
def lane (a f b c s t l r i j k m : ℤ) (p : Point) :=
  band a f (X p) ∧ band b c (Y p) ∧ band s t (Z p) ∧ three l r i j k m (D p)
def lineTotal (a f b c s t l r i j k m : ℤ) :=
  block a f b c s t l r + (block a f b c s t i j + block a f b c s t k m)
def army (a f g h b c s t l r i j k m : ℤ) (p : Point) :=
  (band a f (X p) ∨ band g h (X p)) ∧ band b c (Y p) ∧
  band s t (Z p) ∧ three l r i j k m (D p)
def total (a f g h b c s t l r i j k m : ℤ) :=
  lineTotal a f b c s t l r i j k m + lineTotal g h b c s t l r i j k m

variable {n : ℕ} {a f g h b c s t l r i j k m : ℤ}
lemma lane_count (hx : 0 ≤ a ∧ a ≤ f) (hy : 0 ≤ b ∧ b ≤ c)
    (hz : s ≤ t ∧ t ≤ 2*(n:ℤ)) (hd : l ≤ r ∧ r ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m) :
    mass n (lane a f b c s t l r i j k m) = lineTotal a f b c s t l r i j k m := by
  let P := fun u v p => band a f (X p) ∧ band b c (Y p) ∧ band s t (Z p) ∧ band u v (D p)
  have e (u v : ℤ) (hu : u ≤ v) : mass n (P u v) = block a f b c s t u v :=
    mass_block hx.1 hx.2 hy.1 hy.2 hz.1 hz.2 hu
  rw [lineTotal,← e l r hd.1,← e i j hd.2.2.1,← e k m hd.2.2.2.2]
  rw [← split n (fun p => P i j p ∨ P k m p) (P i j) (P k m)
    (fun p => Iff.rfl) (by intro p hp hq; have a1 := hp.2.2.2.2; have a2 := hq.2.2.2.1; omega)]
  apply split
  · intro p
    simp only [lane,three,P]
    tauto
  · intro p hp hq
    have d1 := hp.2.2.2.2
    rcases hq with hq | hq <;> have d2 := hq.2.2.2.1 <;> omega

theorem army_count (hx : 0 ≤ a ∧ a ≤ f ∧ f ≤ g ∧ g ≤ h)
    (hy : 0 ≤ b ∧ b ≤ c) (hz : s ≤ t ∧ t ≤ 2*(n:ℤ))
    (hd : l ≤ r ∧ r ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m) :
    mass n (army a f g h b c s t l r i j k m) = total a f g h b c s t l r i j k m := by
  rw [total,← lane_count (a:=a) (f:=f) ⟨hx.1,hx.2.1⟩ hy hz hd,
    ← lane_count (a:=g) (f:=h) ⟨by omega,hx.2.2.2⟩ hy hz hd]
  apply split
  · intro p
    simp only [army,lane]
    tauto
  · intro p hp hq
    have hf := hp.1.2
    have hg := hq.1.1
    omega

def white (n : ℕ) (z : Cuts) := army 0 z.A z.B z.C 0 z.H 0 z.S (-n:ℤ) z.L z.I z.J z.K z.R
def black (n : ℕ) (z : Cuts) := army z.A z.B z.C n z.H n z.S (2*n) z.L z.I z.J z.K z.R n
def W (n : ℕ) (z : Cuts) := total 0 z.A z.B z.C 0 z.H 0 z.S (-n:ℤ) z.L z.I z.J z.K z.R
def B (n : ℕ) (z : Cuts) := total z.A z.B z.C n z.H n z.S (2*n) z.L z.I z.J z.K z.R n

variable {z : Cuts}

theorem counts (hz : Ordered n z) :
    mass n (white n z) = W n z ∧ mass n (black n z) = B n z := by
  obtain ⟨row,col,sums,diffs⟩ := hz
  constructor
  · unfold white W
    apply army_count <;> omega
  · unfold black B
    apply army_count <;> omega

abbrev Cell (n : ℕ) := Fin n × Fin n
def raw (p : Cell n) : Point := (p.1.val,p.2.val)

noncomputable def occupied (n : ℕ) (P : Point → Prop) : Finset (Cell n) := by
  classical
  exact univ.filter (fun p => P (raw p))

lemma mem_occupied {P : Point → Prop} {p : Cell n} :
    p ∈ occupied n P ↔ P (raw p) := by
  classical
  simp [occupied]

theorem on_board (P : Point → Prop) (h : ∀ p, P p → p.1 < n ∧ p.2 < n) :
    ((occupied n P).card : ℤ) = mass n P := by
  unfold mass
  congr 1
  apply card_bij (fun p _ => raw p)
  · intro p hp
    rw [in_points]
    exact ⟨by simp only [raw]; omega,by simp only [raw]; omega,mem_occupied.mp hp⟩
  · intro p _ q _ e
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · intro p hp
    have e := (in_points.mp hp).2.2
    exact ⟨(⟨p.1,(h p e).1⟩,⟨p.2,(h p e).2⟩),mem_occupied.mpr e,rfl⟩

theorem peaceful (hz : Ordered n z) {p q : Cell n}
    (hw : white n z (raw p)) (hb : black n z (raw q)) : ¬ OnLine p q := by
  obtain ⟨_,col,_,diffs⟩ := hz
  obtain ⟨wc,wr,ws,wd⟩ := hw
  obtain ⟨bc,br,bs,bd⟩ := hb
  rintro (e|e|e|e)
  · simp only [band,X,raw] at wc bc
    omega
  · simp only [band,Y,raw] at wr br
    omega
  · simp only [three,band,D,X,Y,raw] at wd bd
    omega
  · simp only [band,Z,X,Y,raw] at ws bs
    omega

/-- Two explicit armies of the stated integer sizes, for every ordered
system of ten raw cuts. No analysis, approximation or optimality is assumed. -/
theorem placement (hz : Ordered n z) :
    ∃ w b : ℕ, Coexist n w b ∧ (w:ℤ) = W n z ∧ (b:ℤ) = B n z := by
  refine ⟨_,_,⟨occupied n (white n z),occupied n (black n z),rfl,rfl,
    fun _ hp _ hq => peaceful hz (mem_occupied.mp hp) (mem_occupied.mp hq)⟩,?_,?_⟩
  · refine (on_board _ ?_).trans (counts hz).1
    intro p hp
    have h := hz.row
    have c := hz.col
    obtain ⟨j,k,_⟩ := hp
    simp only [band,X,Y] at j k
    omega
  · refine (on_board _ ?_).trans (counts hz).2
    intro p hp
    have c := hz.col
    obtain ⟨j,k,_⟩ := hp
    simp only [band,X,Y] at j k
    omega

/-- Arbitrary integer subquotas can be attained in the same position. -/
theorem quotas (hz : Ordered n z) {w b : ℕ} (hw : (w:ℤ) ≤ W n z) (hb : (b:ℤ) ≤ B n z) :
    Coexist n w b := by
  obtain ⟨_,_,hc,ew,eb⟩ := placement hz
  exact OddQueens.Opt.trim hc (by omega) (by omega)
end Ordinary
