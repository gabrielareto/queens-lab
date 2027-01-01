module
public import Std
@[expose] public section


/-! Independent domination on ordinary rectangular boards.
    Tested with Lean 4.28.0 and its bundled standard library. -/
namespace Rectangles

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All coordinates start at zero. Equality of squares is allowed here. -/
def hit (r c x y : Nat) : Prop :=
  r = x ∨ c = y ∨ r + y = x + c ∨ r + c = x + y

instance (r c x y : Nat) : Decidable (hit r c x y) := by unfold hit; infer_instance

/-- Exactly k distinct nonattacking queens dominating all cells. -/
def placement (m n k : Nat) (R C : Nat → Nat) : Prop :=
  (∀ a, a < k → R a < m ∧ C a < n) ∧
  (∀ a b, a < k → b < k → hit (R a) (C a) (R b) (C b) → a = b) ∧
  (∀ x y, x < m → y < n → ∃ a, a < k ∧ hit (R a) (C a) x y)

def existsPlacement (m n k : Nat) : Prop := ∃ R C, placement m n k R C
def proposed (m n : Nat) := min (m - 1) (n / 2 - 1)
def good (t : Nat) : Prop := t % 6 = 1 ∨ t % 6 = 5

theorem good_iff (t : Nat) : good t ↔ Nat.gcd t 6 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 6 t]
  unfold good
  have ht := Nat.mod_lt t (by decide : 0 < 6)
  generalize t % 6 = z at *
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
  rcases this with h|h|h|h|h|h <;> subst z <;> decide

/-- A low coordinate label represents each residue exactly once. -/
structure Complete (t : Nat) (u : Nat → Nat) : Prop where
  onto : ∀ b, b < t → ∃ j, j < t ∧ u j % t = b
  inj : ∀ i j, i < t → j < t → u i % t = u j % t → i = j

def phi (t h j : Nat) := (2*j + 2*h) % t
def delta (t h j : Nat) := t + phi t h j - j
def sigma (t h j : Nat) := phi t h j + j

section
variable {t h : Nat}

theorem reduce (v : Nat) (hv : v < 3*t) :
    v = v%t ∨ v = v%t + t ∨ v = v%t + 2*t := by
  by_cases a : v < t
  · rw [Nat.mod_eq_of_lt a]; omega
  rw [Nat.mod_eq_sub_mod (by omega : v ≥ t)]
  by_cases b : v - t < t
  · rw [Nat.mod_eq_of_lt b]; omega
  rw [Nat.mod_eq_sub_mod (by omega : v - t ≥ t),
      Nat.mod_eq_of_lt (by omega : v - t - t < t)]
  omega

theorem offset_bounds (hh : 4*h ≤ t) (j : Nat) (hj : j < t) :
    h ≤ delta t h j ∧ delta t h j < 2*t-h ∧
    h ≤ sigma t h j ∧ sigma t h j < 2*t-h := by
  have a := reduce (t:=t) (2*j+2*h) (by omega)
  have b := Nat.mod_lt (2*j+2*h) (by omega : 0<t)
  unfold delta sigma phi
  omega

private theorem residue_eq (t v b : Nat)
    (hb : b < t) (hv : v = b ∨ v = b + t ∨ v = b + 2*t) : v%t = b := by
  rcases hv with a|a|a
  · rw [a,Nat.mod_eq_of_lt hb]
  · rw [a,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
  · rw [a,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]

theorem twice (ht : good t) : Complete t (fun j => 2*j) := by
  unfold good at ht
  constructor
  · intro b hb
    by_cases h : b%2 = 0
    · exact ⟨b/2, by omega, residue_eq t _ _ hb (by omega)⟩
    · exact ⟨(b+t)/2, by omega, residue_eq t _ _ hb (by omega)⟩
  · intro i j hi hj he
    have a := reduce (t:=t) (2*i) (by omega)
    have b := reduce (t:=t) (2*j) (by omega)
    omega

theorem thrice (ht : good t) : Complete t (fun j => 3*j) := by
  unfold good at ht
  constructor
  · intro b hb
    by_cases h : b%3 = 0
    · exact ⟨b/3, by omega, residue_eq t _ _ hb (by omega)⟩
    by_cases k : (b+t)%3 = 0
    · exact ⟨(b+t)/3, by omega, residue_eq t _ _ hb (by omega)⟩
    · exact ⟨(b+2*t)/3, by omega, residue_eq t _ _ hb (by omega)⟩
  · intro i j hi hj he
    have a := reduce (t:=t) (3*i) (by omega)
    have b := reduce (t:=t) (3*j) (by omega)
    omega

theorem identityLow : Complete t (fun j => j) := by
  constructor
  · intro b hb
    exact ⟨b,hb,Nat.mod_eq_of_lt hb⟩
  · intro i j hi hj he
    rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he

theorem shift {u v : Nat → Nat} (hc : Complete t u)
    (a : Nat) (ha : a < t)
    (hv : ∀ i, i < t → v i % t = (u i % t + a) % t) : Complete t v := by
  constructor
  · intro b hb
    by_cases h : a ≤ b
    · obtain ⟨j,hj,e⟩ := hc.onto (b-a) (by omega)
      exact ⟨j,hj,by rw [hv j hj,e,Nat.sub_add_cancel h,Nat.mod_eq_of_lt hb]⟩
    · obtain ⟨j,hj,e⟩ := hc.onto (b+t-a) (by omega)
      exact ⟨j,hj,by rw [hv j hj,e,Nat.sub_add_cancel (by omega : a ≤ b+t),
        Nat.add_mod_right,Nat.mod_eq_of_lt hb]⟩
  · intro i j hi hj he
    apply hc.inj i j hi hj
    rw [hv i hi,hv j hj] at he
    have hu := Nat.mod_lt (u i) (by omega : 0 < t)
    have hw := Nat.mod_lt (u j) (by omega : 0 < t)
    have h1 := reduce (t:=t) (u i % t + a) (by omega)
    have h2 := reduce (t:=t) (u j % t + a) (by omega)
    omega

theorem good.pos (ht : good t) : 0 < t := by unfold good at ht; omega

theorem columns (ht : good t) (hh : 4*h ≤ t) : Complete t (phi t h) := by
  have := ht.pos
  apply shift (twice ht) (2*h) (by omega)
  intro j _
  unfold phi
  rw [Nat.mod_mod,Nat.mod_add_mod]

theorem diffs (ht : good t) (hh : 4*h ≤ t) : Complete t (delta t h) := by
  have := ht.pos
  apply shift identityLow (2*h) (by omega)
  intro j hj
  rw [Nat.mod_add_mod]
  have e := reduce (t:=t) (2*j+2*h) (by omega)
  have f := Nat.mod_lt (2*j+2*h) ht.pos
  unfold delta phi
  rcases e with e|e|e
  · rw [show t + (2*j+2*h)%t - j = j+2*h+t by omega, Nat.add_mod_right]
  · rw [show t + (2*j+2*h)%t - j = j+2*h by omega]
  · rw [show j+2*h = t + (2*j+2*h)%t - j + t by omega, Nat.add_mod_right]

theorem sums (ht : good t) (hh : 4*h ≤ t) : Complete t (sigma t h) := by
  have := ht.pos
  apply shift (thrice ht) (2*h) (by omega)
  intro j _
  unfold sigma phi
  rw [Nat.mod_add_mod,Nat.mod_add_mod,show 2*j+2*h+j = 3*j+2*h by omega]

/-- A line label splits uniquely into its high and low indices. -/
theorem unique_label {u : Nat → Nat} (hc : Complete t u)
    {r s i j : Nat} (hi : i < t) (hj : j < t)
    (he : r*t + u i = s*t + u j) : r = s ∧ i = j := by
  have hm := congrArg (· % t) he
  change (r*t + u i) % t = (s*t + u j) % t at hm
  rw [Nat.mul_comm r t,Nat.mul_comm s t, Nat.mul_add_mod,Nat.mul_add_mod] at hm
  have eq := hc.inj i j hi hj hm
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (by omega),rfl⟩

def band (B : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ d, lo ≤ d → d ≤ hi → ∃ r, r < 14 ∧ B r = d

/-- Enough consecutive high labels cover a whole interval even if low labels wrap. -/
theorem fill {B u : Nat → Nat} {lo hi a b w : Nat}
    (ht : 0 < t) (hb : band B lo hi) (hc : Complete t u)
    (bounds : ∀ j, j < t → a ≤ u j ∧ u j < b)
    (hlo : (lo-1)*t + b ≤ w) (hhi : w < (hi+1)*t + a) :
    ∃ r j, r < 14 ∧ j < t ∧ B r * t + u j = w := by
  obtain ⟨j,hj,e⟩ := hc.onto (w%t) (Nat.mod_lt w ht)
  obtain ⟨left,right⟩ := bounds j hj
  have x := Nat.div_add_mod (u j) t
  have y := Nat.div_add_mod w t
  rw [Nat.mul_comm t] at x y
  let d := w / t - u j / t
  have he : d*t + u j = w := by
    unfold d
    rw [Nat.sub_mul]
    omega
  have low : lo ≤ d := by
    apply Decidable.byContradiction
    intro hn
    have := Nat.mul_le_mul_right t (by omega : d ≤ lo-1)
    omega
  have high : d ≤ hi := by
    apply Decidable.byContradiction
    intro hn
    have := Nat.mul_le_mul_right t (by omega : hi+1 ≤ d)
    omega
  obtain ⟨r,hr,er⟩ := hb d low high
  exact ⟨r,j,hr,hj,by rw [er]; exact he⟩

/-- Base row r+1. The stored difference is column minus row plus 14. -/
def col (r : Nat) : Nat :=
  [29,20,10,19,7,9,13,16,18,11,15,17,12,14][r]?.getD 0

def dcol (r : Nat) := col r + 13 - r
def scol (r : Nat) := col r + r + 1

theorem col_limits (r : Nat) (hr : r < 14) : 7 ≤ col r ∧ col r ≤ 29 := by
  have H : ∀ i : Fin 14, 7 ≤ col i.val ∧ col i.val ≤ 29 := by decide +kernel
  exact H ⟨r,hr⟩

def distinct (b : Nat → Nat) : Prop :=
  ∀ r s, r < 14 → s < 14 → b r = b s → r = s

theorem base_distinct : distinct col ∧ distinct dcol ∧ distinct scol := by
  have H : ∀ i j : Fin 14, col i.val = col j.val ∨ dcol i.val = dcol j.val ∨
      scol i.val = scol j.val → i.val = j.val := by decide +kernel
  exact ⟨fun i j hi hj e => H ⟨i,hi⟩ ⟨j,hj⟩ (.inl e),
    fun i j hi hj e => H ⟨i,hi⟩ ⟨j,hj⟩ (.inr (.inl e)),
    fun i j hi hj e => H ⟨i,hi⟩ ⟨j,hj⟩ (.inr (.inr e))⟩

theorem finite_band {b : Nat → Nat} {l u : Nat}
    (H : ∀ d : Fin (u+1), l ≤ d.val → ∃ i : Fin 14, b i.val = d.val) :
    band b l u := by
  intro d hd hd'
  obtain ⟨i,he⟩ := H ⟨d,by omega⟩ hd
  exact ⟨i.val,i.isLt,he⟩

theorem col_band : band col 9 20 := finite_band (by decide +kernel)
theorem diff_band : band dcol 13 23 := finite_band (by decide +kernel)
theorem sum_band : band scol 20 30 := finite_band (by decide +kernel)
theorem row_band : band (fun i => i+1) 1 14 := finite_band (by decide +kernel)

def diagD (t : Nat) (p : Nat → Nat) (j : Nat) := t + p j - j
def diagS (p : Nat → Nat) (j : Nat) := p j + j

/-- A modular solution with a margin on both ordinary diagonal labels. -/
structure Tile (t h : Nat) (p : Nat → Nat) : Prop where
  pos : 0 < t
  margin : h ≤ t
  small : ∀ j, j < t → p j < t
  cols : Complete t p
  diffs : Complete t (diagD t p)
  sums : Complete t (diagS p)
  bounds : ∀ j, j < t → h ≤ diagD t p j ∧ diagD t p j < 2*t-h ∧
                         h ≤ diagS p j ∧ diagS p j < 2*t-h

theorem affine (ht : good t) (hh : 4*h ≤ t) : Tile t h (phi t h) :=
  ⟨ht.pos,by omega,fun _ _ => Nat.mod_lt _ ht.pos,columns ht hh,
    diffs ht hh,sums ht hh,offset_bounds hh⟩

variable {p : Nat → Nat}

def X (t h : Nat) (r j : Nat) := (r+1)*t + j + h
def Y (t h : Nat) (p : Nat → Nat) (r j : Nat) := col r*t + p j + h

theorem diff_eq {r j : Nat} (hr : r < 14) (hj : j < t) :
    dcol r*t + diagD t p j + X t h r j = Y t h p r j + 15*t := by
  have b := Nat.mul_le_mul_right t (by omega : r ≤ 13)
  unfold X Y dcol diagD
  rw [Nat.sub_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem sum_eq (r j : Nat) :
    scol r*t + diagS p j + 2*h = X t h r j + Y t h p r j := by
  unfold X Y scol diagS
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem limits (T : Tile t h p) {r j : Nat} (hr : r < 14) (hj : j < t) :
    t+h ≤ X t h r j ∧ X t h r j < 15*t+h ∧
    7*t+h ≤ Y t h p r j ∧ Y t h p r j < 30*t+2*h := by
  obtain ⟨hl,hu⟩ := col_limits r hr
  have a := Nat.mul_le_mul_right t hl
  have b := Nat.mul_le_mul_right t hu
  have c := Nat.mul_le_mul_right t (by omega : r ≤ 13)
  have f : p j < t := T.small j hj
  unfold X Y
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem independent (T : Tile t h p) {r s i j : Nat}
    (hr : r < 14) (hs : s < 14) (hi : i < t) (hj : j < t)
    (he : hit (X t h r i) (Y t h p r i) (X t h s j) (Y t h p s j)) :
    r = s ∧ i = j := by
  rcases he with e|e|e|e
  · have a := unique_label identityLow hi hj (Nat.add_right_cancel e :
        (r+1)*t + i = (s+1)*t + j)
    exact ⟨Nat.add_right_cancel a.1,a.2⟩
  · have a := unique_label (T.cols) hi hj (Nat.add_right_cancel e :
        col r*t + p i = col s*t + p j)
    exact ⟨base_distinct.1 r s hr hs a.1, a.2⟩
  · have er := diff_eq (p:=p) (h:=h) hr hi
    have es := diff_eq (p:=p) (h:=h) hs hj
    have a := unique_label (T.diffs) hi hj
      (by omega : dcol r*t + diagD t p i = dcol s*t + diagD t p j)
    exact ⟨base_distinct.2.1 r s hr hs a.1,a.2⟩
  · have er := sum_eq (p:=p) (t:=t) (h:=h) r i
    have es := sum_eq (p:=p) (t:=t) (h:=h) s j
    have a := unique_label (T.sums) hi hj
      (by omega : scol r*t + diagS p i = scol s*t + diagS p j)
    exact ⟨base_distinct.2.2 r s hr hs a.1,a.2⟩

theorem dominates (T : Tile t h p) (x y : Nat)
    (hx : x < 15*t+h) (hy : y < 30*t+2*h) :
    ∃ r j, r < 14 ∧ j < t ∧ hit (X t h r j) (Y t h p r j) x y := by
  have hp := T.pos
  have hh := T.margin
  by_cases a : t+h ≤ x
  · obtain ⟨r,j,hr,hj,e⟩ := fill (a:=0) (b:=t) (w:=x-h) hp row_band identityLow
      (fun i hi => ⟨Nat.zero_le _,hi⟩) (by omega) (by omega)
    refine ⟨r,j,hr,hj,Or.inl ?_⟩
    unfold X
    omega
  by_cases b : y < 9*t+h
  · obtain ⟨r,j,hr,hj,e⟩ := fill (a:=h) (b:=2*t-h) (w:=y+15*t-x) hp
      diff_band (T.diffs)
      (fun i hi => ⟨(T.bounds i hi).1,(T.bounds i hi).2.1⟩)
      (by omega) (by omega)
    have er := diff_eq (p:=p) (h:=h) hr hj
    exact ⟨r,j,hr,hj,Or.inr (Or.inr (Or.inl (by omega)))⟩
  by_cases c : y < 21*t+h
  · obtain ⟨r,j,hr,hj,e⟩ := fill (a:=0) (b:=t) (w:=y-h) hp col_band (T.cols)
      (fun j hj => ⟨Nat.zero_le _,T.small j hj⟩) (by omega) (by omega)
    refine ⟨r,j,hr,hj,Or.inr (Or.inl ?_)⟩
    unfold Y
    omega
  · obtain ⟨r,j,hr,hj,e⟩ := fill (a:=h) (b:=2*t-h) (w:=x+y-2*h) hp
      sum_band (T.sums) (fun i hi => (T.bounds i hi).2.2)
      (by omega) (by omega)
    have er := sum_eq (p:=p) (t:=t) (h:=h) r j
    exact ⟨r,j,hr,hj,Or.inr (Or.inr (Or.inr (by omega)))⟩

def row (t h : Nat) (a : Nat) := X t h (a/t) (a%t)
def column (t h : Nat) (p : Nat → Nat) (a : Nat) := Y t h p (a/t) (a%t)

theorem index_pair (ht : 0 < t) {r j : Nat} (hr : r < 14) (hj : j < t) :
    ∃ a, a < 14*t ∧ a/t = r ∧ a%t = j := by
  refine ⟨t*r+j,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right t (by omega : r ≤ 13)
    rw [Nat.mul_comm t r]
    omega
  · rw [Nat.mul_add_div ht,Nat.div_eq_of_lt hj,Nat.add_zero]
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem untrimmed (T : Tile t h p) :
    placement (15*t+h) (30*t+2*h) (14*t) (row t h) (column t h p) := by
  have hp := T.pos
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have H := limits T ((Nat.div_lt_iff_lt_mul hp).2 ha) (Nat.mod_lt a hp)
    exact ⟨H.2.1,H.2.2.2⟩
  · intro a b ha hb he
    obtain ⟨e,f⟩ := independent T ((Nat.div_lt_iff_lt_mul hp).2 ha)
      ((Nat.div_lt_iff_lt_mul hp).2 hb) (Nat.mod_lt a hp) (Nat.mod_lt b hp) he
    have eq := Nat.div_add_mod a t
    rw [e,f,Nat.div_add_mod] at eq
    exact eq.symm
  · intro x y hx hy
    obtain ⟨r,j,hr,hj,e⟩ := dominates T x y hx hy
    obtain ⟨a,ha,e1,e2⟩ := index_pair hp hr hj
    exact ⟨a,ha,by unfold row column; rw [e1,e2]; exact e⟩

/-- Deleting empty initial rows and columns preserves all remaining attacks. -/
theorem crop {M N m n k : Nat} {R C : Nat → Nat}
    (H : placement M N k R C) (hm : m ≤ M) (hn : n ≤ N)
    (bounds : ∀ a, a < k → M-m ≤ R a ∧ N-n ≤ C a) : existsPlacement m n k := by
  refine ⟨fun a => R a - (M-m), fun a => C a - (N-n), ?_,?_,?_⟩
  · intro a ha
    have := H.1 a ha
    have hb := bounds a ha
    dsimp only
    omega
  · intro a b ha hb he
    have ba := bounds a ha
    have bb := bounds b hb
    apply H.2.1 a b ha hb
    dsimp only at he
    unfold hit at *
    omega
  · intro x y hx hy
    obtain ⟨a,ha,he⟩ := H.2.2 (x+(M-m)) (y+(N-n)) (by omega) (by omega)
    have ba := bounds a ha
    refine ⟨a,ha,?_⟩
    dsimp only
    unfold hit at *
    omega

theorem tile_rectangles {m n : Nat} (T : Tile t h p)
    (hm : 14*t ≤ m) (hm' : m ≤ 15*t+h)
    (hn : 23*t+h ≤ n) (hn' : n ≤ 30*t+2*h) : existsPlacement m n (14*t) := by
  apply crop (untrimmed T) hm' hn'
  intro a ha
  have H := limits T ((Nat.div_lt_iff_lt_mul T.pos).2 ha) (Nat.mod_lt a T.pos)
  unfold row column
  omega

/-- Main finite construction. -/
theorem rectangles {m n : Nat} (hg : Nat.gcd t 6 = 1) (hh : 4*h ≤ t)
    (hm : 14*t ≤ m) (hm' : m ≤ 15*t+h)
    (hn : 23*t+h ≤ n) (hn' : n ≤ 30*t+2*h) : existsPlacement m n (14*t) := by
  exact tile_rectangles (affine ((good_iff t).2 hg) hh) hm hm' hn hn'

theorem original_family (hg : Nat.gcd t 6 = 1) :
    existsPlacement (15*t) (30*t) (14*t) :=
  rectangles (h:=0) hg (by omega) (by omega) (by omega) (by omega) (by omega)

theorem unbounded_gap (d : Nat) :
    ∃ m k, 0 < m ∧ existsPlacement m (2*m) k ∧ k+d ≤ proposed m (2*m) := by
  let u := 6*d+1
  have hu : good u := by unfold good u; omega
  refine ⟨15*u,14*u,by unfold u; omega,?_,?_⟩
  · rw [show 2*(15*u) = 30*u by omega]
    exact original_family ((good_iff u).1 hu)
  · unfold proposed u
    omega

end

theorem next_good (L : Nat) :
    ∃ t, good t ∧ L ≤ 15*t+t/4 ∧ 61*t ≤ 4*L+243 := by
  let a := (4*L+60)/61
  have H : good a ∨ good (a+1) ∨ good (a+2) ∨ good (a+3) := by
    have V : ∀ i : Fin 6, good i.val ∨ good (i.val+1) ∨ good (i.val+2) ∨ good (i.val+3) := by
      unfold good
      decide +kernel
    have H := V ⟨a%6, Nat.mod_lt a (by decide)⟩
    unfold good at *
    simpa only [Nat.mod_mod,Nat.mod_add_mod] using H
  rcases H with h|h|h|h
  · exact ⟨a,h,by unfold a; omega,by unfold a; omega⟩
  · exact ⟨a+1,h,by unfold a; omega,by unfold a; omega⟩
  · exact ⟨a+2,h,by unfold a; omega,by unfold a; omega⟩
  · exact ⟨a+3,h,by unfold a; omega,by unfold a; omega⟩

def scale (m n : Nat) := max m ((n+1)/2)

/-- Finite form of the result for an interval of aspect ratios. -/
theorem range_bound (m n : Nat)
    (margin : 56 * scale m n + 3402 < 61 * proposed m n) :
    ∃ k, existsPlacement m n k ∧ 61*k ≤ 56*scale m n+3402 ∧ k < proposed m n := by
  obtain ⟨t,ht,large,small⟩ := next_good (scale m n)
  unfold scale proposed at *
  refine ⟨14*t,?_,by omega,by omega⟩
  exact rectangles (h:=t/4) ((good_iff t).1 ht) (by omega)
    (by omega) (by omega) (by omega) (by omega)

theorem one_per_row (m : Nat) : existsPlacement m (2*m) m := by
  refine ⟨fun i => i,fun i => 2*i,?_,?_,?_⟩
  · intro a ha
    dsimp only
    omega
  · intro a b ha hb he
    dsimp only [hit] at he
    omega
  · intro x y hx _
    exact ⟨x,hx,Or.inl rfl⟩

theorem double_width (m : Nat) :
    ∃ k, existsPlacement m (2*m) k ∧ 61*k ≤ 56*m+3402 := by
  obtain ⟨t,ht,large,small⟩ := next_good m
  by_cases a : 14*t ≤ m
  · exact ⟨14*t,rectangles (h:=t/4) ((good_iff t).1 ht) (by omega)
      a large (by omega) (by omega),by omega⟩
  · exact ⟨m,one_per_row m,by omega⟩

theorem eventually_fails (m : Nat) (hm : 693 ≤ m) :
    ∃ k, existsPlacement m (2*m) k ∧ k < proposed m (2*m) := by
  obtain ⟨k,hp,hk⟩ := double_width m
  unfold proposed
  exact ⟨k,hp,by omega⟩

/-- A direct calculation on the eight cells. This does not claim optimality. -/
def R8 (i : Nat) := [1,2,4,5,6,7,8,9][i]?.getD 0
def C8 (i : Nat) := [17,2,8,11,9,14,5,10][i]?.getD 0

theorem eight : placement 10 20 8 R8 C8 := by
  have A : ∀ i : Fin 8, R8 i.val < 10 ∧ C8 i.val < 20 := by decide +kernel
  have B : ∀ i j : Fin 8, hit (R8 i.val) (C8 i.val) (R8 j.val) (C8 j.val) →
      i.val = j.val := by decide +kernel
  have D : ∀ x : Fin 10, ∀ y : Fin 20,
      ∃ i : Fin 8, hit (R8 i.val) (C8 i.val) x.val y.val := by decide +kernel
  refine ⟨fun a ha => A ⟨a,ha⟩,fun a b ha hb => B ⟨a,ha⟩ ⟨b,hb⟩,?_⟩
  intro x y hx hy
  obtain ⟨i,hi⟩ := D ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨i.val,i.isLt,hi⟩

theorem counterexample : existsPlacement 10 20 8 ∧ 8 < proposed 10 20 :=
  ⟨⟨R8,C8,eight⟩,by decide⟩

end Rectangles


/-! A 23-point modular pattern and a finite version of the 11/12 bound. -/
namespace Rectangles
set_option autoImplicit false
set_option maxHeartbeats 2500000

def P (a : Nat) : Nat :=
  [6,16,14,5,18,4,22,20,2,10,13,9,12,0,11,19,21,1,3,7,15,17,8][a]?.getD 0
def PD (a : Nat) := 22 + P a - a
def PS (a : Nat) := P a + a

theorem finite_complete (u : Nat → Nat)
    (a : ∀ b : Fin 23, ∃ i : Fin 23, u i.val % 23 = b.val)
    (b : ∀ i j : Fin 23, u i.val % 23 = u j.val % 23 → i.val = j.val) :
    Complete 23 u := by
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := a ⟨x,hx⟩
    exact ⟨i.val,i.isLt,hi⟩
  · exact fun i j hi hj => b ⟨i,hi⟩ ⟨j,hj⟩

theorem P_complete : Complete 23 P := finite_complete _ (by decide +kernel) (by decide +kernel)
theorem PD_complete : Complete 23 PD := finite_complete _ (by decide +kernel) (by decide +kernel)
theorem PS_complete : Complete 23 PS := finite_complete _ (by decide +kernel) (by decide +kernel)

theorem P_bounds (r : Nat) (hr : r < 23) :
    P r < 23 ∧ 6 ≤ PD r ∧ PD r ≤ 38 ∧ 6 ≤ PS r ∧ PS r ≤ 38 := by
  have H : ∀ i : Fin 23, P i.val < 23 ∧ 6 ≤ PD i.val ∧ PD i.val ≤ 38 ∧
      6 ≤ PS i.val ∧ PS i.val ≤ 38 := by decide +kernel
  exact H ⟨r,hr⟩

variable {t h : Nat} {p : Nat → Nat}

def productLabel (t : Nat) (A u : Nat → Nat) (z : Nat) :=
  A (z/t)*t + u (z%t)

theorem digit_iff (t : Nat) (v b : Nat) :
    v % (23*t) = b % (23*t) ↔ v%t = b%t ∧ v/t%23 = b/t%23 := by
  have E (w : Nat) : w % (23*t) / t = w/t%23 := by
    rw [Nat.mul_comm 23, Nat.mod_mul_right_div_self]
  constructor
  · intro he
    rw [← E, ← E b, ← Nat.mod_mul_left_mod v 23 t, ← Nat.mod_mul_left_mod b 23 t,he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨e,f⟩
    have H (w : Nat) := Nat.div_add_mod (w % (23*t)) t
    have x := H v
    have y := H b
    rw [E,Nat.mod_mul_left_mod,e,f] at x
    rw [E,Nat.mod_mul_left_mod] at y
    exact x.symm.trans y

theorem complete_product {A u : Nat → Nat} (ht : 0 < t) (ha : Complete 23 A)
    (hu : Complete t u) (hs : ∀ j, j < t → u j < 2*t) :
    Complete (23*t) (productLabel t A u) := by
  have carry (j : Nat) (hj : j < t) :
      Complete 23 (fun i => A i + u j / t) := by
    apply shift ha (u j/t)
    · have := (Nat.div_lt_iff_lt_mul ht).2 (hs j hj)
      omega
    · intro i _
      rw [Nat.mod_add_mod]
  have low (z : Nat) : productLabel t A u z % t = u (z%t) % t := by
    unfold productLabel
    rw [Nat.mul_comm,Nat.mul_add_mod]
  have high (z : Nat) : productLabel t A u z / t = A (z/t) + u (z%t)/t := by
    unfold productLabel
    rw [Nat.mul_comm,Nat.mul_add_div ht]
  constructor
  · intro b hb
    obtain ⟨j,hj,e⟩ := hu.onto (b%t) (Nat.mod_lt b ht)
    obtain ⟨i,hi,f⟩ := (carry j hj).onto (b/t) ((Nat.div_lt_iff_lt_mul ht).2 hb)
    have h1 : t*i+j < 23*t := by
      have := Nat.mul_le_mul_right t (by omega : i ≤ 22)
      rw [Nat.mul_comm t i]
      omega
    refine ⟨t*i+j,h1,?_⟩
    have he : productLabel t A u (t*i+j) % (23*t) = b % (23*t) := by
      apply (digit_iff t _ _).2
      rw [low,high,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mul_add_div ht,
        Nat.div_eq_of_lt hj,Nat.add_zero, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul ht).2 hb)]
      exact ⟨e,f⟩
    exact he.trans (Nat.mod_eq_of_lt hb)
  · intro x y hx hy he
    obtain ⟨l,r⟩ := (digit_iff t _ _).1 he
    rw [low,low] at l
    have e := hu.inj (x%t) (y%t) (Nat.mod_lt _ ht) (Nat.mod_lt _ ht) l
    rw [high,high,e] at r
    have f := (carry (y%t) (Nat.mod_lt y ht)).inj (x/t) (y/t)
      ((Nat.div_lt_iff_lt_mul ht).2 hx) ((Nat.div_lt_iff_lt_mul ht).2 hy) r
    have eq := Nat.div_add_mod x t
    rw [e,f,Nat.div_add_mod] at eq
    exact eq.symm

theorem replaceLabel {m : Nat} {u v : Nat → Nat} (hc : Complete m u)
    (e : ∀ i, i < m → v i = u i) : Complete m v := by
  constructor
  · intro b hb
    obtain ⟨i,hi,he⟩ := hc.onto b hb
    exact ⟨i,hi,(congrArg (· % m) (e i hi)).trans he⟩
  · intro i j hi hj he
    rw [e i hi, e j hj] at he
    exact hc.inj i j hi hj he

theorem amplify (T : Tile t h p) : Tile (23*t) (6*t+h) (productLabel t P p) := by
  have hp := T.pos
  have hm := T.margin
  have dx (z : Nat) (hz : z < 23*t) :
      diagD (23*t) (productLabel t P p) z = productLabel t PD (diagD t p) z := by
    have H := Nat.div_add_mod z t
    rw [Nat.mul_comm t] at H
    have h1 := Nat.mod_lt z hp
    have h2 := (Nat.div_lt_iff_lt_mul hp).2 hz
    have h3 := Nat.mul_le_mul_right t (by omega : z/t ≤ 22)
    dsimp only [productLabel,diagD,PD]
    rw [Nat.sub_mul,Nat.add_mul]
    omega
  have sx (z : Nat) (_hz : z < 23*t) :
      diagS (productLabel t P p) z = productLabel t PS (diagS p) z := by
    have H := Nat.div_add_mod z t
    rw [Nat.mul_comm t] at H
    dsimp only [productLabel,diagS,PS]
    rw [Nat.add_mul]
    omega
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro z hz
    have a := (P_bounds _ ((Nat.div_lt_iff_lt_mul hp).2 hz)).1
    have b := Nat.mul_le_mul_right t (by omega : P (z/t) ≤ 22)
    have c := T.small _ (Nat.mod_lt z hp)
    unfold productLabel
    omega
  · exact complete_product hp P_complete T.cols (fun j hj => by have := T.small j hj; omega)
  · apply replaceLabel _ dx
    exact complete_product hp PD_complete T.diffs
      (fun j hj => by have := T.bounds j hj; omega)
  · apply replaceLabel _ sx
    exact complete_product hp PS_complete T.sums
      (fun j hj => by have := T.bounds j hj; omega)
  · intro z hz
    rw [dx z hz,sx z hz]
    obtain ⟨_,d1,d2,s1,s2⟩ := P_bounds _ ((Nat.div_lt_iff_lt_mul hp).2 hz)
    have a := Nat.mul_le_mul_right t d1
    have b := Nat.mul_le_mul_right t d2
    have c := Nat.mul_le_mul_right t s1
    have d := Nat.mul_le_mul_right t s2
    have e := T.bounds _ (Nat.mod_lt z hp)
    unfold productLabel
    omega

/-- After d substitutions, q=23^d, t=q*s and 11*h=3*(t-s). -/
theorem iterate_tile (s : Nat) (hs : good s) (d : Nat) :
    ∃ h p, Tile (23^d*s) h p ∧ 11*h + 3*s = 3*(23^d*s) := by
  induction d with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨0,phi s 0,affine hs (by omega),by omega⟩
  | succ d ih =>
    obtain ⟨h,p,T,e⟩ := ih
    rw [Nat.pow_succ,Nat.mul_comm (23^d) 23,Nat.mul_assoc]
    exact ⟨6*(23^d*s)+h,productLabel (23^d*s) P p,amplify T,by omega⟩

theorem good_near (a : Nat) :
    ∃ s, good s ∧ a ≤ s ∧ s ≤ a+3 := by
  have H : good a ∨ good (a+1) ∨ good (a+2) ∨ good (a+3) := by
    have V : ∀ i : Fin 6, good i.val ∨ good (i.val+1) ∨ good (i.val+2) ∨ good (i.val+3) := by
      unfold good
      decide +kernel
    have H := V ⟨a%6, Nat.mod_lt a (by decide)⟩
    unfold good at *
    simpa only [Nat.mod_mod,Nat.mod_add_mod] using H
  rcases H with h|h|h|h
  · exact ⟨a,h,by omega,by omega⟩
  · exact ⟨a+1,h,by omega,by omega⟩
  · exact ⟨a+2,h,by omega,by omega⟩
  · exact ⟨a+3,h,by omega,by omega⟩

def budget (L q : Nat) := 11*L + 672*q + 3*(L/q)

/-- Choose the inner size using only integer arithmetic. -/
theorem choose_tile (L d : Nat) : ∃ t h p, Tile t h p ∧ L ≤ 15*t+h ∧
    12*(14*t) ≤ budget L (23^d) := by
  let q := 23^d
  let B := 168*q-3
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hb : 0 < B := by unfold B; omega
  let a := 11*L/B
  obtain ⟨s,hs,ls,us⟩ := good_near (a+1)
  have low : 11*L < s*B := (Nat.div_lt_iff_lt_mul hb).1 ls
  have h1 := Nat.div_mul_le_self (11*L) B
  change a * B ≤ 11 * L at h1
  have h2 := Nat.mul_le_mul_right B us
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h2
  have h3 := Nat.mul_le_mul_right a (by unfold B; omega : 11*q ≤ B)
  rw [Nat.mul_assoc,Nat.mul_comm B a,Nat.mul_comm q a] at h3
  have h4 : a ≤ L/q := (Nat.le_div_iff_mul_le hq).2 (by omega)
  obtain ⟨h,p,T,e⟩ := iterate_tile s hs d
  change 11*h + 3*s = 3*(q*s) at e
  have val : s*B = 11*(15*(q*s)+h) := by
    unfold B
    rw [Nat.mul_comm s,Nat.sub_mul,Nat.mul_assoc]
    omega
  refine ⟨q*s,h,p,T,by omega,?_⟩
  change 12*(14*(q*s)) ≤ 11*L + 672*q + 3*(L/q)
  have eq : B+3 = 168*q := by unfold B; omega
  omega

theorem iterated_double (m d : Nat) :
    ∃ k, existsPlacement m (2*m) k ∧ 12*k ≤ budget m (23^d) := by
  obtain ⟨t,h,p,T,hm,hk⟩ := choose_tile m d
  have := T.margin
  by_cases a : 14*t ≤ m
  · exact ⟨14*t,tile_rectangles T a hm (by omega) (by omega),hk⟩
  · exact ⟨m,one_per_row m,by omega⟩

theorem iterated_range (m n d : Nat)
    (margin : budget (scale m n) (23^d) < 12*proposed m n) :
    ∃ k, existsPlacement m n k ∧ 12*k ≤ budget (scale m n) (23^d) ∧ k < proposed m n := by
  obtain ⟨t,h,p,T,hm,hk⟩ := choose_tile (scale m n) d
  have := T.margin
  unfold scale proposed at *
  exact ⟨14*t,tile_rectangles T (by omega) (by omega) (by omega) (by omega),hk,by omega⟩

theorem which_power (z : Nat) :
    ∃ d : Nat, 23^d ≤ z+1 ∧ z+1 < 23 * 23^d := by
  induction z with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ z ih =>
    obtain ⟨d,h1,h2⟩ := ih
    by_cases h : z+2 < 23 * 23^d
    · exact ⟨d,by omega,h⟩
    · exact ⟨d+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

/-- Choose a power of 23 on the scale of a positive integer square-root ceiling. -/
theorem square_budget {L z : Nat} (hz : 0 < z) (hl : L ≤ z*z) :
    ∃ d, budget L (23^d) ≤ 11*L + 741*z := by
  obtain ⟨d,h1,h2⟩ := which_power (z-1)
  have he : z-1+1 = z := by omega
  rw [he] at h1 h2
  have H := Nat.mul_lt_mul_of_pos_right h2 hz
  rw [Nat.mul_right_comm] at H
  have h3 : L/23^d < 23*z :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 23))).2 (by omega)
  exact ⟨d,by unfold budget; omega⟩

theorem sqrt_double (m z : Nat) (hz : 0 < z) (hm : m ≤ z*z) :
    ∃ k, existsPlacement m (2*m) k ∧ 12*k ≤ 11*m + 741*z := by
  obtain ⟨d,hd⟩ := square_budget hz hm
  obtain ⟨k,hp,hk⟩ := iterated_double m d
  exact ⟨k,hp,Nat.le_trans hk hd⟩

theorem sqrt_range (m n z : Nat) (hz : 0 < z) (hl : scale m n ≤ z*z)
    (margin : 11*scale m n + 741*z < 12*proposed m n) :
    ∃ k, existsPlacement m n k ∧ 12*k ≤ 11*scale m n + 741*z ∧ k < proposed m n := by
  obtain ⟨d,hd⟩ := square_budget hz hl
  obtain ⟨k,hp,hk,hb⟩ := iterated_range m n d (by omega)
  exact ⟨k,hp,Nat.le_trans hk hd,hb⟩

end Rectangles


/-! Independent statement of the targets.
    Use bounded coordinates and equal absolute distances in the two axes. -/
namespace BoardCheck
set_option autoImplicit false

abbrev Cell (m n : Nat) := Fin m × Fin n

def distance (x y : Nat) := (x-y)+(y-x)

def sees {m n : Nat} (a b : Cell m n) : Prop :=
  a.1.val = b.1.val ∨ a.2.val = b.2.val ∨
    distance a.1.val b.1.val = distance a.2.val b.2.val

def valid (m n k : Nat) : Prop :=
  ∃ q : Fin k → Cell m n,
    (∀ i j, q i = q j → i = j) ∧
    (∀ i j, i ≠ j → ¬sees (q i) (q j)) ∧
    ∀ x : Cell m n, ∃ i, sees (q i) x

theorem same_lines {m n : Nat} (a b : Cell m n) :
    sees a b ↔ Rectangles.hit a.1.val a.2.val b.1.val b.2.val := by
  unfold sees distance Rectangles.hit
  omega

theorem valid_of_placement {m n k : Nat} (h : Rectangles.existsPlacement m n k) :
    valid m n k := by
  obtain ⟨r,c,hb,hi,hd⟩ := h
  let q : Fin k → Cell m n := fun i =>
    (⟨r i.val,(hb i.val i.isLt).1⟩,⟨c i.val,(hb i.val i.isLt).2⟩)
  have aux (i j : Fin k) (e : sees (q i) (q j)) : i = j :=
    Fin.ext (hi i.val j.val i.isLt j.isLt ((same_lines _ _).1 e))
  refine ⟨q,?_,fun i j ne e => ne (aux i j e),?_⟩
  · intro i j he
    apply aux
    rw [he]
    exact Or.inl rfl
  · intro x
    obtain ⟨i,bi,v⟩ := hd _ _ x.1.isLt x.2.isLt
    exact ⟨⟨i,bi⟩,(same_lines _ _).2 v⟩

theorem eight : valid 10 20 8 ∧ 8 < min (10-1) (20/2-1) :=
  ⟨valid_of_placement Rectangles.counterexample.1,by decide⟩

theorem family (t : Nat) (hg : Nat.gcd t 6 = 1) : valid (15*t) (30*t) (14*t) :=
  valid_of_placement (Rectangles.original_family hg)

theorem shift_and_trim (t h m n : Nat) (hg : Nat.gcd t 6 = 1) (hh : 4*h ≤ t)
    (hm : 14*t ≤ m) (hm' : m ≤ 15*t+h)
    (hn : 23*t+h ≤ n) (hn' : n ≤ 30*t+2*h) : valid m n (14*t) :=
  valid_of_placement (Rectangles.rectangles hg hh hm hm' hn hn')

theorem gap (d : Nat) : ∃ m k, 0 < m ∧ valid m (2*m) k ∧ k+d ≤ m-1 := by
  obtain ⟨m,k,hm,hk,g⟩ := Rectangles.unbounded_gap d
  unfold Rectangles.proposed at g
  exact ⟨m,k,hm,valid_of_placement hk,by omega⟩

theorem all_m (m : Nat) : ∃ k, valid m (2*m) k ∧ 61*k ≤ 56*m+3402 := by
  obtain ⟨k,hp,hk⟩ := Rectangles.double_width m
  exact ⟨k,valid_of_placement hp,hk⟩

theorem all_large (m : Nat) (hm : 693 ≤ m) : ∃ k, valid m (2*m) k ∧ k < m-1 := by
  obtain ⟨k,hp,hk⟩ := all_m m
  exact ⟨k,hp,by omega⟩

theorem finite_iteration (m d : Nat) :
    ∃ k, valid m (2*m) k ∧ 12*k ≤ 11*m + 672*23^d + 3*(m / 23^d) := by
  obtain ⟨k,hp,hk⟩ := Rectangles.iterated_double m d
  exact ⟨k,valid_of_placement hp,hk⟩

theorem asymptotic_bound (m z : Nat) (hz : 0 < z) (hm : m ≤ z*z) :
    ∃ k, valid m (2*m) k ∧ 12*k ≤ 11*m + 741*z := by
  obtain ⟨k,hp,hk⟩ := Rectangles.sqrt_double m z hz hm
  exact ⟨k,valid_of_placement hp,hk⟩

theorem aspect_ratios (m n z : Nat) (hz : 0 < z) (hl : max m ((n+1)/2) ≤ z*z)
    (hm : 11*max m ((n+1)/2) + 741*z < 12*min (m-1) (n/2-1)) :
    ∃ k, valid m n k ∧ 12*k ≤ 11*max m ((n+1)/2) + 741*z ∧
      k < min (m-1) (n/2-1) := by
  obtain ⟨k,hp,hk,hb⟩ := Rectangles.sqrt_range m n z hz hl hm
  exact ⟨k,valid_of_placement hp,hk,hb⟩

/-- A uniform linear saving on closed subintervals of the open range.
    The two aspect inequalities express distance from its endpoints.
    No real limits or noncomputable real constants enter the statement. -/
theorem uniform_gap (R : Nat) (hr : 0 < R) :
    ∃ M : Nat, ∀ m n : Nat, M ≤ m →
      11*(R*m) + m ≤ 6*(R*n) → 11*(R*n) + 2*m ≤ 24*(R*m) →
      ∃ k, valid m n k ∧ k < min (m-1) (n/2-1) ∧
        24*(R*k) + m ≤ 24*(R*min (m-1) (n/2-1)) := by
  obtain ⟨e,_,h⟩ := Rectangles.which_power (24*R)
  let d := e+1
  let q := 23^d
  have hq : 24*R ≤ q := by
    unfold q d
    rw [Nat.pow_succ]
    omega
  refine ⟨2800*(R*q),?_⟩
  intro m n hm hleft hright
  let L := Rectangles.scale m n
  let B := Rectangles.proposed m n
  have rq : R ≤ R*q := Nat.le_mul_of_pos_right _ (by omega)
  have mpos : 0 < m := by omega
  have nle : n ≤ 3*m := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_left_comm R 3]
    omega
  have hl : L ≤ 2*m := by unfold L Rectangles.scale; omega
  have floor : 11*(R*L) + m ≤ 12*(R*B) + 18*R := by
    by_cases small : n ≤ 2*m
    · have hL : L = m := by unfold L Rectangles.scale; omega
      have hb : n ≤ 2*B + 3 := by unfold B Rectangles.proposed; omega
      have hh := Nat.mul_le_mul_left R hb
      rw [Nat.mul_add,Nat.mul_left_comm R 2,Nat.mul_comm R 3] at hh
      rw [hL]
      omega
    · have hb : m ≤ B+1 := by unfold B Rectangles.proposed; omega
      have hL : 2*L ≤ n+1 := by unfold L Rectangles.scale; omega
      have hh := Nat.mul_le_mul_left R hb
      have hh' := Nat.mul_le_mul_left R hL
      rw [Nat.mul_add,Nat.mul_one] at hh
      rw [Nat.mul_left_comm R 2,Nat.mul_add,Nat.mul_one] at hh'
      omega
  have hc := Nat.mul_le_mul_right (L/q) hq
  rw [Nat.mul_assoc] at hc
  have hd : q*(L/q) ≤ L := Nat.mul_div_le L q
  have estimate : 2*(R*Rectangles.budget L q) + m ≤ 24*(R*B) := by
    unfold Rectangles.budget
    rw [Nat.mul_add R,Nat.mul_add R,Nat.mul_left_comm R 11,
        Nat.mul_left_comm R 672,Nat.mul_left_comm R 3]
    omega
  have strict : Rectangles.budget L q < 12*B := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    rw [Nat.mul_left_comm R 12]
    omega
  obtain ⟨k,hp,hk,hb⟩ := Rectangles.iterated_range m n d strict
  have hh : R*(12*k) ≤ R*Rectangles.budget L q := Nat.mul_le_mul_left R hk
  rw [Nat.mul_left_comm R 12] at hh
  refine ⟨k,valid_of_placement hp,hb,?_⟩
  change 24*(R*k) + m ≤ 24*(R*B)
  omega

#print axioms uniform_gap
#print axioms eight
#print axioms family
#print axioms shift_and_trim
#print axioms gap
#print axioms all_m
#print axioms all_large
#print axioms finite_iteration
#print axioms asymptotic_bound
#print axioms aspect_ratios
end BoardCheck


namespace BoardCheck
set_option autoImplicit false

def dominates (m n k : Nat) : Prop :=
  ∃ q : Fin k → Cell m n,
    (∀ i j, q i = q j → i = j) ∧ ∀ x : Cell m n, ∃ i, sees (q i) x

theorem forget_independence {m n k : Nat} (h : valid m n k) : dominates m n k := by
  obtain ⟨q,hq,_,hcover⟩ := h
  exact ⟨q,hq,hcover⟩

theorem proposed_bound_false :
    ¬ (∀ m n k : Nat, 1 ≤ m → m ≤ n → 2 ≤ n → dominates m n k →
       min (m-1) (n/2-1) ≤ k) := by
  intro h
  exact Nat.not_le_of_lt eight.2
    (h 10 20 8 (by decide) (by decide) (by decide) (forget_independence eight.1))

theorem both (m z : Nat) (hz : 0 < z) (hs : m ≤ z*z) :
    ∃ k, valid m (2*m) k ∧ dominates m (2*m) k ∧
       61*k ≤ 56*m+3402 ∧ 12*k ≤ 11*m+741*z ∧ (693 ≤ m → k < m-1) := by
  obtain ⟨a,ha,ha'⟩ := all_m m
  obtain ⟨b,hb,hb'⟩ := asymptotic_bound m z hz hs
  by_cases h : a ≤ b
  · exact ⟨a,ha,forget_independence ha,ha',by omega,by omega⟩
  · exact ⟨b,hb,forget_independence hb,by omega,hb',by omega⟩

theorem seventy : valid 75 150 70 ∧ min (75-1) (150/2-1) = 74 :=
  ⟨family 5 (by decide), by decide⟩

theorem central_tile_fails :
    ∀ j : Fin 5, ¬sees (m:=15) (n:=15)
      (⟨5+j.val, by omega⟩, ⟨5+(2*j.val)%5, by omega⟩) (0,4) := by
  unfold sees distance
  decide +kernel

theorem distance_discriminator :
    ¬sees (m:=3) (n:=6) (0,0) (1,2) ∧ (0-1 : Nat) = 0-2 := by
  unfold sees distance
  decide

end BoardCheck
