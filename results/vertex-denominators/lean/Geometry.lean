import Question
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Corner
open VertexQuestion
variable {q : ℕ} {x y : Fin q → ℝ}

def Whole (t : ℝ) : Prop := ∃ k : ℤ, t = k

theorem Whole.sub {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i-j, by push_cast; rfl⟩

theorem Whole.add {a b : ℝ} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j, by push_cast; rfl⟩

theorem wholeNat (d : ℕ) : Whole d := ⟨d, by simp⟩
theorem wholeZero : Whole 0 := ⟨0, by simp⟩

structure Inc (x y u v : Fin q → ℝ) : Prop where
  col : ∀ i j, x i = x j → u i = u j
  row : ∀ i j, y i = y j → v i = v j
  dif : ∀ i j, x i - y i = x j - y j → u i - v i = u j - v j
  sum : ∀ i j, x i + y i = x j + y j → u i + v i = u j + v j

def Rigid (x y : Fin q → ℝ) : Prop :=
  ∀ u v, Inc x y u v → ∃ a b t : ℝ, ∀ i, u i = a+t*x i ∧ v i = b+t*y i

/-- A common real multiplier making every difference integral must be integral. -/
def Primitive (x y : Fin q → ℝ) : Prop :=
  ∀ t : ℝ, (∀ i j, Whole (t * (x i - x j))) →
    (∀ i j, Whole (t * (y i - y j))) → Whole t

structure Shape (x y : Fin q → ℝ) : Prop where
  rigid : Rigid x y
  prim : Primitive x y
  lattice : ∀ i, Whole (x i) ∧ Whole (y i)

theorem Shape.shift (p : Shape x y) {c : ℝ} (hc : Whole c) :
    Shape (fun i => x i + c) y := by
  refine ⟨?_, ?_, fun i => ⟨(p.lattice i).1.add hc, (p.lattice i).2⟩⟩
  · intro u v h
    obtain ⟨a,b,t,g⟩ := p.rigid u v
      ⟨fun i j e => h.col i j (by linarith), h.row,
       fun i j e => h.dif i j (by linarith),
       fun i j e => h.sum i j (by linarith)⟩
    exact ⟨a-t*c,b,t,fun i => ⟨by dsimp; rw [(g i).1]; ring, (g i).2⟩⟩
  · intro t h k
    exact p.prim t (fun i j => by simpa using h i j) k

/-- A clockwise quarter turn with arbitrary integral translation. -/
theorem Shape.turn (p : Shape x y) {c d : ℝ} (hc : Whole c) (hd : Whole d) :
    Shape (fun i => y i + c) (fun i => d - x i) := by
  refine ⟨?_, ?_, fun i => ⟨(p.lattice i).2.add hc, hd.sub (p.lattice i).1⟩⟩
  · intro u v h
    obtain ⟨a,b,t,g⟩ := p.rigid (fun i => -v i) u
      ⟨fun i j e => congrArg Neg.neg (h.row i j (by linarith)),
       fun i j e => h.col i j (by linarith),
       fun i j e => by
         have z := h.sum i j (by linarith)
         linarith,
       fun i j e => by
         have z := h.dif i j (by linarith)
         linarith⟩
    refine ⟨b-t*c, -a-t*d,t,fun i => ?_⟩
    obtain ⟨f,g'⟩ := g i
    dsimp at *
    constructor <;> linarith
  · intro t h k
    refine p.prim t (fun i j => ?_) (fun i j => by simpa using h i j)
    have e : x i - x j = d - x j - (d - x i) := by ring
    rw [e]
    exact k j i

def front (x : Fin q → ℝ) : Fin (q+1) → ℝ := Fin.cons 0 x

@[simp] theorem front_zero : front x 0 = 0 := rfl
@[simp] theorem front_succ (i : Fin q) : front x i.succ = x i := rfl

/-- The only two additional equations used are a row and an x−y diagonal. -/
theorem Shape.attach (p : Shape x y) (r s : Fin q)
    (hr : y r = 0) (hs : x s = y s) : Shape (front x) (front y) := by
  constructor
  · intro u v h
    obtain ⟨a,b,t,g⟩ := p.rigid (fun i => u i.succ) (fun i => v i.succ)
      ⟨fun i j => h.col i.succ j.succ, fun i j => h.row i.succ j.succ,
       fun i j => h.dif i.succ j.succ, fun i j => h.sum i.succ j.succ⟩
    refine ⟨a,b,t,?_⟩
    intro i
    refine Fin.cases ?_ g i
    have e := h.row 0 r.succ (by simp [hr])
    have f := h.dif 0 s.succ (by simp [hs])
    have gr := (g r).2
    have gs := g s
    rw [hr] at gr
    rw [hs] at gs
    simp only [front_zero, mul_zero, add_zero]
    constructor <;> linarith
  · exact fun t h k => p.prim t (fun i j => h i.succ j.succ) (fun i j => k i.succ j.succ)
  · intro i
    exact Fin.cases ⟨wholeZero, wholeZero⟩ p.lattice i

end Corner
