module

public import Std

@[expose] public section

/-! The finite list-size argument with rational probabilities. A denotes
side information, Z is the result to be predicted. The application uses
duplicate-free lists of all possible axes and outcomes. -/
namespace Queens.MaskLists

variable {A Z : Type}

def total (f : A → Rat) : List A → Rat
  | [] => 0
  | x :: xs => f x + total f xs

def kept (p : Z → Rat) (L : Z → Bool) (zs : List Z) : Rat :=
  total p (zs.filter L)

/-- Each observed axis pair a has its own acceptance test L a. -/
def success (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (L : A → Z → Bool) : Rat :=
  total (fun a => w a * kept (p a) (L a) zs) axes

def heavy (p : A → Z → Rat) (u : Rat) (a : A) (z : Z) := decide (u ≤ p a z)

private theorem add_le {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)

private theorem add_zero_le {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  simpa only [Rat.add_zero] using add_le (Rat.le_refl (a:=a)) h

private theorem captured (p : Z → Rat) (L E : Z → Bool) (zs : List Z) (u : Rat)
    (hu : 0 ≤ u) (hp : ∀ z, 0 ≤ p z) (atom : ∀ z, E z = false → p z ≤ u) :
    kept p L zs ≤ kept p E zs + ↑(zs.filter L).length * u := by
  unfold kept
  induction zs with
  | nil => simp [total, Rat.add_zero]
  | cons z zs ih =>
    have h : (if L z then p z else 0) ≤
        (if E z then p z else 0) + (if L z then u else 0) := by
      cases hl : L z <;> cases he : E z
      · simp [Rat.add_zero]
      · simpa [Rat.add_zero] using hp z
      · simpa [Rat.zero_add] using atom z he
      · simpa using add_zero_le (a:=p z) hu
    have r := add_le h ih
    rw [Rat.add_assoc, Rat.add_left_comm (if L z then u else 0), ← Rat.add_assoc] at r
    cases hl : L z <;> cases he : E z <;>
      simpa only [List.filter_cons, hl, he, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons, Rat.natCast_add, Rat.add_mul, Rat.natCast_ofNat, Rat.one_mul,
        Rat.add_zero, Rat.zero_add, total, Rat.add_comm u] using r

private theorem average (xs : List A) (w f g : A → Rat) (r : Rat) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a, f a ≤ g a + r) :
    total (fun a => w a * f a) xs ≤ total (fun a => w a * g a) xs + total w xs * r := by
  induction xs with
  | nil => simp [total,Rat.add_zero]
  | cons a xs ih =>
    have h' := Rat.mul_le_mul_of_nonneg_left (h a) (hw a)
    rw [Rat.mul_add] at h'
    have r' := add_le h' ih
    simp only [total, Rat.add_mul, Rat.add_assoc] at *
    rw [Rat.add_left_comm (w a * r)] at r'
    exact r'

/-- Arbitrary adaptive lists, conditional mass at most u off E. -/
theorem list_bound (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (L E : A → Z → Bool) (m : Nat) (u : Rat)
    (hw : ∀ a, 0 ≤ w a) (norm : total w axes = 1)
    (hp : ∀ a z, 0 ≤ p a z) (hu : 0 ≤ u)
    (small : ∀ a, (zs.filter (L a)).length ≤ m)
    (atom : ∀ a z, E a z = false → p a z ≤ u) :
    success axes zs w p L ≤ success axes zs w p E + ↑m * u := by
  have bound (a : A) : kept (p a) (L a) zs ≤ kept (p a) (E a) zs + ↑m * u :=
    Rat.le_trans (captured _ _ _ _ u hu (hp a) (atom a))
      (Rat.add_le_add_left.mpr
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (small a)) hu))
  have := average axes w _ _ _ hw bound
  rw [norm,Rat.one_mul] at this
  exact this

private theorem few (p : Z → Rat) (zs : List Z) (u : Rat) (hp : ∀ z, 0 ≤ p z) :
    ↑(zs.filter (fun z => decide (u ≤ p z))).length * u ≤ total p zs := by
  induction zs with
  | nil => simp [total]
  | cons z zs ih =>
    by_cases h : u ≤ p z
    · simpa [List.filter_cons,h,Rat.natCast_add,Rat.add_mul,total,Rat.add_comm u] using
        add_le h ih
    · simpa [List.filter_cons,h,total,Rat.zero_add] using add_le (hp z) ih

/-- Keep exactly the high-probability atoms, including all ties. -/
theorem short_list (axes : List A) (zs : List Z) (w : A → Rat)
    (p : A → Z → Rat) (u : Rat) (hp : ∀ a z, 0 ≤ p a z)
    (norm : ∀ a, total (p a) zs = 1) :
    ∃ L : A → Z → Bool, (∀ a, ↑(zs.filter (L a)).length * u ≤ (1 : Rat)) ∧
      success axes zs w p (fun a z => !(L a z)) =
      success axes zs w p (fun a z => decide (p a z < u)) := by
  refine ⟨heavy p u, ?_, ?_⟩
  · intro a
    have := few (p a) zs u (hp a)
    rw [norm] at this
    exact this
  · have eq : (fun a z => !(heavy p u a z)) = (fun a z => decide (p a z < u)) := by
      funext a z
      by_cases h : u ≤ p a z
      · have nh := Rat.not_lt.mpr h
        simp [heavy,h,nh]
      · have ht := Rat.not_le.mp h
        simp [heavy,h,ht]
    rw [eq]

#print axioms list_bound
#print axioms short_list
end Queens.MaskLists
