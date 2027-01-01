module

public import Init

@[expose] public section

/-!
After substituting the two polynomial identities, clearing denominators
uses only elementary equalities in a commutative ring. The injectivity
hypotheses record exactly which factors have to be nonzero in a field.
-/
namespace ExactRay
variable {R : Type} [Lean.Grind.CommRing R]

private theorem residual (t D E τ n T κ ε c : R) :
    D*(D*(t*(84*n^2 + ε*24*n +144*τ^2*c))) - D*(D*(t*(576*(T+κ*τ)))) =
      144*τ^2*t*(D^2*c + 2*(ε*t*t+t)*D*E) -
        24*D*(ε*t+1)*(12*t^2*E*τ^2 - D*n) -
        D^2*(t*(576*(T+κ*τ)-84*n^2) + 24*n) := by
  grind

theorem constant {t D E τ n T κ ε c : R}
    (cancel : ∀ a b:R, D*(D*(t*a)) = D*(D*(t*b)) → a=b)
    (cost : D^2*c + 2*(ε*t*t+t)*D*E=0)
    (scale : 12*t^2*E*τ^2 = D*n)
    (main : t*(576*(T+κ*τ)-84*n^2) = -24*n) :
    84*n^2 + ε*24*n +144*τ^2*c =576*(T+κ*τ) := by
  apply cancel
  have h := residual t D E τ n T κ ε c
  rw [cost,scale,main] at h
  clear cancel cost scale main
  grind

theorem prices {t D K κ qW qB a b g v : R}
    (cancel : ∀ x y:R, 2*t*D*x=2*t*D*y → x=y)
    (diff : D*a-D*b=4*(D*g))
    (cost : (t-1)*(D*a)+(t+1)*(D*b)=8*t*(t*t-1)*K*v)
    (loss : 2*D*κ = -(t*t-1)*K)
    (white : 2*t*qW=t+1) (black : 2*t*qB=1-t) :
    a=4*qW*g-8*κ*v ∧ b=4*qB*g-8*κ*v := by
  constructor
  · apply cancel
    calc
      _ = (t-1)*(D*a)+(t+1)*(D*b)+(t+1)*(D*a-D*b) := by
        clear cancel diff cost loss white black
        grind
      _ = -8*t*(2*D*κ)*v+4*(2*t*qW)*(D*g) := by
        rw [cost,diff,loss,white]
        clear cancel diff cost loss white black
        grind
      _ = _ := by
        clear cancel diff cost loss white black
        grind
  · apply cancel
    calc
      _ = (t-1)*(D*a)+(t+1)*(D*b)+(1-t)*(D*a-D*b) := by
        clear cancel diff cost loss white black
        grind
      _ = -8*t*(2*D*κ)*v+4*(2*t*qB)*(D*g) := by
        rw [cost,diff,loss,black]
        clear cancel diff cost loss white black
        grind
      _ = _ := by
        clear cancel diff cost loss white black
        grind
end ExactRay
