module

public import Queens.Local
public import Queens.Cross
public import Queens.Overlap

@[expose] public section

/-! From geometry to the two least cutoffs. The statements use positive board
sizes admitting a tuple of distinct occupied squares. All tuples representing
a given set are present. No sampling, quotient or choice of a particular
maximizer enters the definitions. -/

namespace Queens.Transfer
open Queens.Frame Queens.Score Queens.Local

def Start (q b : Nat) : Prop := 0 < b ∧ ∃ C : Fin q → Cell, Valid b C

def First (q t b : Nat) : Prop :=
  Start q b ∧ ∀ (n v : Nat) (C : Fin q → Cell), b ≤ n → Maximum q n v →
    Near n v t C → Independent C

def Second (q t b : Nat) : Prop :=
  Start q b ∧ ∀ (n v w : Nat) (C : Fin q → Cell), b ≤ n → Maximum q n v →
    Maximum q (n+2) w → (Near n v t C ↔ Near (n+2) w t C)

def Least (P : Nat → Prop) (b : Nat) := P b ∧ ∀ c, P c → b ≤ c

variable {q t b n v w : Nat} {C : Fin q → Cell}

private theorem firstAux (single : ShadowLaw) (attack : AttackLaw)
    (size : 14*(q-1)+3+t ≤ n) (opt : Maximum q n v) (near : Near n v t C) :
    Independent C :=
  nonattack single (fun _ _ => Queens.Overlap.twelve)
    (fun _ _ _ => attack _ _ _) size opt near

private theorem closeToCentre (single : ShadowLaw) (attack : AttackLaw)
    (size : 33*(q-1)+7+3*t ≤ n) (opt : Maximum q n v) (near : Near n v t C) :
    Independent C ∧ Central n (11*(q-1)+2+t) C := by
  have ind := firstAux single attack (by omega) opt near
  exact ⟨ind, central single (fun _ _ => Queens.Overlap.twelve) Queens.Cross.three
    (by omega) opt near ind⟩

theorem growth {h : Nat} (size : 3*h+1 ≤ n) (hc : Central n h C)
    (hi : Independent C) : score (n+2) C = score n C + 8*q := by
  obtain ⟨_,nd,len,spec⟩ := fresh_count size hc hi
  exact score_by_fresh nd len spec

private theorem up (single : ShadowLaw) (attack : AttackLaw)
    (size : 33*(q-1)+7+3*t ≤ n) (opt : Maximum q n v) (near : Near n v t C) :
    Valid (n+2) C ∧ score (n+2) C = score n C + 8*q := by
  obtain ⟨hi,hc⟩ := closeToCentre single attack size opt near
  exact ⟨⟨fun i => board_add_two (near.1.1 i),near.1.2⟩,growth (by omega) hc hi⟩

private theorem down (single : ShadowLaw) (attack : AttackLaw)
    (size : 33*(q-1)+7+3*t ≤ n) (opt : Maximum q (n+2) w) (near : Near (n+2) w t C) :
    Valid n C ∧ score (n+2) C = score n C + 8*q := by
  obtain ⟨hi,hc⟩ := closeToCentre (t:=t) single attack (by omega) opt near
  have h := central_add_two.mp hc
  exact ⟨⟨central_board (by omega) h,near.1.2⟩,growth (by omega) h hi⟩

theorem step (single : ShadowLaw) (attack : AttackLaw)
    (size : 33*(q-1)+7+3*t ≤ n) (a : Maximum q n v) (b' : Maximum q (n+2) w) :
    w = v + 8*q ∧
    (∀ C : Fin q → Cell, Near n v t C ↔ Near (n+2) w t C) ∧
    (∀ j, j ≤ t → ∀ C : Fin q → Cell, Level n v j C ↔ Level (n+2) w j C) := by
  have eq : w = v + 8*q := by
    obtain ⟨X,hx,ex⟩ := a.1
    obtain ⟨Y,hy,ey⟩ := b'.1
    obtain ⟨vx,gx⟩ := up single attack size a (C:=X) ⟨hx,by omega⟩
    obtain ⟨vy,gy⟩ := down single attack size b' (C:=Y) ⟨hy,by omega⟩
    have low := b'.2 _ vx
    have high := a.2 _ vy
    omega
  refine ⟨eq,?_,?_⟩
  · intro C
    constructor
    · intro hc
      obtain ⟨valid,g⟩ := up single attack size a hc
      have := hc.2
      exact ⟨valid,by omega⟩
    · intro hc
      obtain ⟨valid,g⟩ := down single attack size b' hc
      have := hc.2
      exact ⟨valid,by omega⟩
  · intro j hj C
    constructor
    · rintro ⟨hc,he⟩
      obtain ⟨valid,g⟩ := up single attack size a (C:=C) ⟨hc,by omega⟩
      exact ⟨valid,by omega⟩
    · rintro ⟨hc,he⟩
      obtain ⟨valid,g⟩ := down single attack size b' (C:=C) ⟨hc,by omega⟩
      exact ⟨valid,by omega⟩

theorem first_at (single : ShadowLaw) (attack : AttackLaw) (q t : Nat) :
    First q t (14*(q-1)+3+t) :=
  ⟨⟨by omega,initial (by omega)⟩, fun _ _ _ => firstAux single attack⟩

theorem second_at (single : ShadowLaw) (attack : AttackLaw) (q t : Nat) :
    Second q t (33*(q-1)+7+3*t) :=
  ⟨⟨by omega,initial (by omega)⟩, fun _ _ _ C size a b' =>
    (step single attack size a b').2.1 C⟩

/-- A fixed tuple which survives every two-side enlargement eventually
reaches the independent regime, so it was already independent. -/
theorem first_of_second (single : ShadowLaw) (attack : AttackLaw)
    (s : Second q t b) : First q t b := by
  refine ⟨s.1, ?_⟩
  intro n v C h a x
  have persist (m : Nat) : ∃ w, Maximum q (n+2*m) w ∧ Near (n+2*m) w t C := by
    induction m with
    | zero => exact ⟨v,a,x⟩
    | succ m ih =>
      obtain ⟨u, o, hC⟩ := ih
      have valid : Valid (n+2*m+2) C := ⟨fun i => board_add_two (hC.1.1 i),hC.1.2⟩
      obtain ⟨w, o'⟩ := maximum_feasible ⟨C,valid⟩
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨w,o',(s.2 _ _ _ C (by omega) o o').mp hC⟩
  obtain ⟨_,opt,large⟩ := persist (14*(q-1)+3+t)
  exact firstAux single attack (by omega) opt large

theorem least_exists {P : Nat → Prop} (hp : P b) : ∃ d, Least P d := by
  have t (r : Nat) (h : ∃ i, i ≤ r ∧ P i) : ∃ d, Least P d := by
    induction r with
    | zero =>
      obtain ⟨i,hi,ok⟩ := h
      exact ⟨i,ok,fun _ _ => by omega⟩
    | succ r ih =>
      by_cases e : ∃ i, i ≤ r ∧ P i
      · exact ih e
      · obtain ⟨i,hi,ok⟩ := h
        refine ⟨i,ok,?_⟩
        intro c hc
        have hne : ¬ c ≤ r := fun j => e ⟨c,j,hc⟩
        omega
  exact t b ⟨b,Nat.le_refl _,hp⟩

end Queens.Transfer
