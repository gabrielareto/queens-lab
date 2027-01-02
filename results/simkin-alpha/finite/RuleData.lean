namespace GridRule
abbrev Nodes := List (Nat × Nat)
def L : Nat := 2^528
def trunc (x j : Nat) : Nat := (x^j * L) >>> (528*j)
def raw (r : Nodes) (j : Nat) : Nat :=
  r.foldr (fun p t => p.2 * trunc p.1 j + t) 0
def check (r : Nodes) (j : Nat) : Bool :=
  let v := raw r j * (j+1)
  let e := 256 * L * (j+1)
  decide (v ≤ L*L+e ∧ L*L ≤ v+e)
def shape (r : Nodes) : Bool :=
  r.all (fun p => decide (0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < L)) &&
  decide (r.foldr (fun p t => p.2 + t) 0 < 2*L)
end GridRule
