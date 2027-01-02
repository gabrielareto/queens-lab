import LocalTest
namespace PieceCert
inductive Checked (d : Int) : List (List Int) → List Int → Prop
  | nil : Checked d [] []
  | cons {p v ps vs} : Evidence p v d false → Evidence p v d true →
      Checked d ps vs → Checked d (p :: ps) (v :: vs)

theorem fuse {d a b s t} (h : Checked d a s) (k : Checked d b t) :
    Checked d (a ++ b) (s ++ t) := by
  induction h with
  | nil => exact k
  | cons u v _ ih => exact .cons u v ih

theorem at_row {d a s} (h : Checked d a s) (i : Nat) (hi : i < a.length) (flip : Bool) :
    Evidence (a[i]?.getD []) (s[i]?.getD 0) d flip := by
  induction h generalizing i with
  | nil => simp at hi
  | cons u v _ ih =>
    cases i with
    | zero => cases flip; exact u; exact v
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
end PieceCert
