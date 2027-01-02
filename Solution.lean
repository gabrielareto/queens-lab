module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Finsupp

@[expose] public section

/-!
# Sparse signed counting on square boards

The solution is self-contained relative to Mathlib. The companion Challenge
states the claims with a separate copy of the mathematical definitions.
-/

/-! ## Physical diagonal labels, signed cancellation, and joining opposite sweeps -/

namespace DP622.Support

open Finset
open scoped Classical

abbrev Diag := Bool × ℤ
abbrev Mask := Finset Diag
abbrev Trace := ℕ → Mask
abbrev Rows (n A : ℕ) := Fin A → Option (Fin n)

def physical (n : ℕ) (top : Bool) (p : ℕ) : ℤ :=
  if top then p else (n : ℤ) - 1 - p

def through (r : ℤ) (c : ℕ) : Mask :=
  {(true, (c : ℤ) - r), (false, (c : ℤ) + r)}

def col (r : ℤ) (d : Diag) : ℤ :=
  if d.1 then d.2 + r else d.2 - r

def line (n : ℕ) (r : ℤ) : Mask := (range n).biUnion (through r)

def live (n : ℕ) (top : Bool) (p : ℕ) := line n (physical n top p)

def hits {n A : ℕ} (top : Bool) (P : Rows n A) (p : ℕ) : Mask :=
  if hp : p < A then
    match P ⟨p,hp⟩ with
    | none => ∅
    | some c => through (physical n top p) c.val
  else ∅

theorem mem_through {r : ℤ} {c : ℕ} {d : Diag} :
    d ∈ through r c ↔ col r d = c := by
  rcases d with ⟨s,t⟩
  cases s <;> simp [through, col] <;> omega

theorem mem_line {n : ℕ} {r : ℤ} {d : Diag} :
    d ∈ line n r ↔ 0 ≤ col r d ∧ col r d < n := by
  simp only [line, mem_biUnion, mem_range, mem_through]
  constructor
  · rintro ⟨c,hc,he⟩
    omega
  · intro h
    exact ⟨(col r d).toNat, by omega, by omega⟩

theorem hits_live {n A : ℕ} (top : Bool) (P : Rows n A) (p : ℕ) :
    hits top P p ⊆ live n top p := by
  unfold hits
  split
  · split
    · exact empty_subset _
    · rename_i c _
      intro d hd
      exact mem_biUnion.mpr ⟨c.val, mem_range.mpr c.isLt, hd⟩
  · exact empty_subset _

theorem between {n i p q : ℕ} {top : Bool} {d : Diag}
    (hip : i ≤ p) (hpq : p ≤ q) (hi : d ∈ live n top i)
    (hq : d ∈ live n top q) : d ∈ live n top p := by
  rcases d with ⟨s,t⟩
  cases s <;> cases top <;>
    simp only [live, mem_line, col, physical, ↓reduceIte, Bool.false_eq_true] at * <;> omega

def touched (R : Trace) (p : ℕ) : Mask := (range p).biUnion R

theorem mem_touched {R : Trace} {p : ℕ} {d : Diag} :
    d ∈ touched R p ↔ ∃ i < p, d ∈ R i := by
  simp [touched]

theorem touched_succ (R : Trace) (p : ℕ) : touched R (p+1) = R p ∪ touched R p := by
  rw [touched, range_add_one, biUnion_insert, touched]

def Clean (R : Trace) (p : ℕ) : Prop :=
  ∀ i j, i < j → j < p → Disjoint (R i) (R j)

theorem clean_succ {R : Trace} {p : ℕ} :
    Clean R (p+1) ↔ Clean R p ∧ Disjoint (R p) (touched R p) := by
  constructor
  · intro h
    refine ⟨fun i j hi hj => h i j hi (by omega), disjoint_left.mpr ?_⟩
    intro d hd ht
    obtain ⟨i,hi,hi'⟩ := mem_touched.mp ht
    exact disjoint_left.mp (h i p hi (by omega)) hi' hd
  · rintro ⟨h,h'⟩ i j hi hj
    by_cases he : j = p
    · subst j
      exact disjoint_left.mpr fun d hx hy =>
        disjoint_left.mp h' hy (mem_touched.mpr ⟨i,hi,hx⟩)
    · exact h i j hi (by omega)

def links (R : Trace) (p : ℕ) : Finset (ℕ × Diag) :=
  (range p).biUnion fun j => (R j ∩ touched R j).image (Prod.mk j)

theorem mem_links {R : Trace} {p j : ℕ} {d : Diag} :
    (j,d) ∈ links R p ↔ j < p ∧ d ∈ R j ∧ d ∈ touched R j := by
  simp [links, and_assoc, and_left_comm, and_comm]

theorem consecutive {R : Trace} {p j : ℕ} {d : Diag}
    (he : (j,d) ∈ links R p) :
    ∃! i, i < j ∧ d ∈ R i ∧ ∀ k, i < k → k < j → d ∉ R k := by
  let F := (range j).filter (fun k => d ∈ R k)
  have hF : ∀ k, k ∈ F ↔ k < j ∧ d ∈ R k := by simp [F]
  obtain ⟨a,ha,ha'⟩ := mem_touched.mp (mem_links.mp he).2.2
  have hn : F.Nonempty := ⟨a,(hF a).mpr ⟨ha,ha'⟩⟩
  let i := F.max' hn
  obtain ⟨hi,hi'⟩ := (hF i).mp (F.max'_mem hn)
  have hmax : ∀ k, k < j → d ∈ R k → k ≤ i :=
    fun k hk hk' => F.le_max' k ((hF k).mpr ⟨hk,hk'⟩)
  refine ⟨i, ⟨hi,hi',fun k hki hk hk' => (not_lt.mpr (hmax k hk hk')) hki⟩, ?_⟩
  rintro k ⟨hk,hk',hl⟩
  exact le_antisymm (hmax k hk hk') (le_of_not_gt fun h => hl i h hi hi')

theorem links_empty_iff {R : Trace} {p : ℕ} : links R p = ∅ ↔ Clean R p := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h i j hi hj
    exact disjoint_left.mpr fun d hx hy =>
      h (j,d) (mem_links.mpr ⟨hj,hy,mem_touched.mpr ⟨i,hi,hx⟩⟩)
  · rintro h ⟨j,d⟩ he
    obtain ⟨hj,hd,ht⟩ := mem_links.mp he
    obtain ⟨i,hi,hi'⟩ := mem_touched.mp ht
    exact disjoint_left.mp (h i j hi hj) hi' hd

def sign {α : Type} (J : Finset α) : ℤ := (-1) ^ J.card

theorem cancel {α : Type} (E : Finset α) :
    ∑ J ∈ E.powerset, sign J = if E = ∅ then 1 else 0 := by
  have h := prod_one_add (f := fun _ : α => (-1 : ℤ)) E
  simp only [prod_const] at h
  unfold sign
  rw [← h]
  by_cases he : E = ∅
  · simp [he]
  · have hc : E.card ≠ 0 := mt card_eq_zero.mp he
    simp [he,hc]

theorem cancel_within (X T : Mask) :
    (∑ J ∈ X.powerset, if J ⊆ T then sign J else 0) =
      if Disjoint X T then 1 else 0 := by
  have hf : X.powerset.filter (fun J => J ⊆ T) = (X ∩ T).powerset := by
    ext J
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => subset_inter h.1 h.2, fun h =>
      ⟨Subset.trans h inter_subset_left, Subset.trans h inter_subset_right⟩⟩
  rw [← sum_filter, hf, cancel]
  by_cases hd : Disjoint X T
  · rw [if_pos hd, if_pos (disjoint_iff_inter_eq_empty.mp hd)]
  · rw [if_neg hd, if_neg (mt disjoint_iff_inter_eq_empty.mpr hd)]

def Step (X I O M : Mask) : Prop := O ⊆ X ∧ M = (I \ X) ∪ O

def prior (X M J : Mask) : Mask := (M \ X) ∪ J

theorem step_iff {X I O M J : Mask} (hJ : J ⊆ X) :
    Step X I O M ∧ I ∩ X = J ↔ I = prior X M J ∧ O = M ∩ X := by
  constructor
  · rintro ⟨⟨hO,rfl⟩,rfl⟩
    constructor
    · ext d
      by_cases hx : d ∈ X
      · simp [prior,hx]
      · have ho : d ∉ O := fun h => hx (hO h)
        simp [prior,hx,ho]
    · ext d
      by_cases hx : d ∈ X
      · simp [hx]
      · have ho : d ∉ O := fun h => hx (hO h)
        simp [hx,ho]
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨inter_subset_right, ?_⟩,?_⟩
    · ext d
      by_cases hx : d ∈ X
      · simp [prior,hx]
      · have hj : d ∉ J := fun h => hx (hJ h)
        simp [prior,hx,hj]
    · ext d
      by_cases hx : d ∈ X
      · simp [prior,hx]
      · have hj : d ∉ J := fun h => hx (hJ h)
        simp [hx,hj]

/- Declare the guarded recurrence first to keep its generated matcher
   identical to the one exported by the standalone Challenge. -/
abbrev Guard (n : ℕ) := ∀ {A : ℕ}, Bool → Rows n A → ℕ → Mask → Prop

noncomputable def guardedSweep {n A : ℕ} (D B : Guard n) (top : Bool) (P : Rows n A) :
    ℕ → Mask → ℤ
  | 0, M => if D top P 0 M ∧ B top P 0 M ∧ M = ∅ then 1 else 0
  | p+1, M =>
      if D top P (p+1) M ∧ B top P (p+1) M ∧ M ⊆ live n top (p+1) then
        ∑ J ∈ (hits top P p).powerset, sign J *
          guardedSweep D B top P p (prior (hits top P p) M J)
      else 0

def sweep (L R : Trace) : ℕ → Mask → ℤ
  | 0, M => if M = ∅ then 1 else 0
  | p+1, M =>
      if M ⊆ L (p+1) then
        ∑ J ∈ (R p).powerset, sign J * sweep L R p (prior (R p) M J)
      else 0

def Supported (L R : Trace) (p : ℕ) (M : Mask) : Prop :=
  Clean R p ∧ M ⊆ L p ∧ M ⊆ touched R p

theorem prior_live_iff {n p : ℕ} {top : Bool} {R : Trace} {M J : Mask}
    (hR : ∀ i, R i ⊆ live n top i) (hm : M ⊆ live n top (p+1)) (hJ : J ⊆ R p) :
    (prior (R p) M J ⊆ live n top p ∧ prior (R p) M J ⊆ touched R p) ↔
      M ⊆ touched R (p+1) ∧ J ⊆ touched R p := by
  rw [touched_succ]
  constructor
  · rintro ⟨_,ht⟩
    refine ⟨?_,fun d hd => ht (mem_union.mpr (Or.inr hd))⟩
    intro d hd
    by_cases hr : d ∈ R p
    · exact mem_union.mpr (Or.inl hr)
    · exact mem_union.mpr (Or.inr (ht (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hd,hr⟩)))))
  · rintro ⟨ht,hj⟩
    have hu : M \ R p ⊆ touched R p := by
      intro d hd
      obtain ⟨hd',hr⟩ := mem_sdiff.mp hd
      exact (mem_union.mp (ht hd')).resolve_left hr
    refine ⟨union_subset ?_ (Subset.trans hJ (hR p)),union_subset hu hj⟩
    intro d hd
    obtain ⟨i,hi,hi'⟩ := mem_touched.mp (hu hd)
    exact between hi.le (Nat.le_succ _) (hR i hi') (hm (mem_sdiff.mp hd).1)

theorem sweep_eq {n : ℕ} {top : Bool} {R : Trace}
    (hR : ∀ i, R i ⊆ live n top i) (p : ℕ) (M : Mask) :
    sweep (live n top) R p M = if Supported (live n top) R p M then 1 else 0 := by
  induction p generalizing M with
  | zero =>
    have hc : Clean R 0 := by intro i j _ h; omega
    by_cases hm : M = ∅
    · simp [sweep,Supported,hc,hm]
    · simp [sweep,Supported,hc,touched,hm]
  | succ p ih =>
    rw [sweep]
    by_cases hm : M ⊆ live n top (p+1)
    · rw [if_pos hm]
      have hs : (∑ J ∈ (R p).powerset, sign J *
          sweep (live n top) R p (prior (R p) M J)) =
          ∑ J ∈ (R p).powerset, if Clean R p ∧ M ⊆ touched R (p+1) then
            (if J ⊆ touched R p then sign J else 0) else 0 := by
        refine sum_congr rfl ?_
        intro J hJ
        rw [ih]
        simp only [Supported,prior_live_iff hR hm (mem_powerset.mp hJ),← and_assoc]
        by_cases h : Clean R p ∧ M ⊆ touched R (p+1) <;> simp [h]
      rw [hs, sum_ite_irrel, cancel_within]
      by_cases hc : Clean R p <;> by_cases ht : M ⊆ touched R (p+1) <;>
        simp [Supported,clean_succ,hm,hc,ht]
    · simp [Supported,hm]

theorem sweep_links {n : ℕ} {top : Bool} {R : Trace}
    (hR : ∀ i, R i ⊆ live n top i) (p : ℕ) (M : Mask) :
    sweep (live n top) R p M =
      if M ⊆ live n top p ∧ M ⊆ touched R p then
        ∑ J ∈ (links R p).powerset, sign J
      else 0 := by
  rw [sweep_eq hR, cancel]
  by_cases hc : Clean R p <;> simp [Supported,links_empty_iff,hc]

abbrev Edges := Finset (ℕ × Diag)

def addClosures (K : Edges) (p : ℕ) (J : Mask) : Edges :=
  K ∪ J.image (Prod.mk p)

theorem mem_addClosures {K : Edges} {p i : ℕ} {d : Diag} {J : Mask} :
    (i,d) ∈ addClosures K p J ↔ (i,d) ∈ K ∨ i = p ∧ d ∈ J := by
  rw [addClosures,mem_union,mem_image]
  constructor
  · rintro (h | ⟨_,h,he⟩)
    · exact Or.inl h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨rfl,h⟩
  · rintro (h | ⟨rfl,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d,h,rfl⟩

theorem before_close {R : Trace} {p i : ℕ} {d : Diag} {K : Edges}
    (hk : K ⊆ links R p) (hd : (i,d) ∈ K) : i < p :=
  (mem_links.mp (hk hd)).1

theorem addClosures_inj {R : Trace} {p : ℕ} {K K' : Edges} {J J' : Mask}
    (hk : K ⊆ links R p) (hk' : K' ⊆ links R p)
    (he : addClosures K p J = addClosures K' p J') : K = K' ∧ J = J' := by
  constructor
  · ext ⟨i,d⟩
    have h := Finset.ext_iff.mp he (i,d)
    by_cases hi : i = p
    · have h₁ : (i,d) ∉ K := fun hd => (ne_of_lt (before_close hk hd)) hi
      have h₂ : (i,d) ∉ K' := fun hd => (ne_of_lt (before_close hk' hd)) hi
      simp [h₁,h₂]
    · simpa only [mem_addClosures,hi,false_and,or_false] using h
  · ext d
    have h₁ : (p,d) ∉ K := fun hd => lt_irrefl _ (before_close hk hd)
    have h₂ : (p,d) ∉ K' := fun hd => lt_irrefl _ (before_close hk' hd)
    simpa [mem_addClosures,h₁,h₂] using Finset.ext_iff.mp he (p,d)

theorem sign_addClosures {R : Trace} {p : ℕ} {K : Edges}
    (hk : K ⊆ links R p) (J : Mask) :
    sign (addClosures K p J) = sign J * sign K := by
  have hd : Disjoint K (J.image (Prod.mk p)) := by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact lt_irrefl _ (before_close hk hz)
  have he : Function.Injective (Prod.mk p : Diag → ℕ × Diag) :=
    fun _ _ h => (Prod.mk.inj h).2
  rw [sign,addClosures,card_union_of_disjoint hd,card_image_of_injective _ he,
    pow_add, mul_comm,sign,sign]

inductive Walk (L R : Trace) : ℕ → Mask → List Mask → Edges → Prop
  | start : Walk L R 0 ∅ [] ∅
  | advance {p : ℕ} {I O M : Mask} {T : List Mask} {K : Edges}
      (w : Walk L R p I T K) (s : Step (R p) I O M) (h : M ⊆ L (p+1)) :
      Walk L R (p+1) M (O :: T) (addClosures K p (I ∩ R p))

theorem walk_valid {L R : Trace} {p : ℕ} {M : Mask} {T : List Mask} {K : Edges}
    (w : Walk L R p M T K) :
    (M ⊆ L p ∧ M ⊆ touched R p) ∧ K ⊆ links R p := by
  induction w with
  | start => exact ⟨⟨empty_subset _,empty_subset _⟩,empty_subset _⟩
  | @advance p I O M T K w s h ih =>
    refine ⟨⟨h,?_⟩,?_⟩
    · rw [s.2,touched_succ]
      intro d hd
      rcases mem_union.mp hd with hl | hr
      · exact mem_union.mpr (Or.inr (ih.1.2 (mem_sdiff.mp hl).1))
      · exact mem_union.mpr (Or.inl (s.1 hr))
    · rintro ⟨i,d⟩ hd
      rcases mem_addClosures.mp hd with hi | ⟨rfl,hi⟩
      · obtain ⟨hl,hr,ht⟩ := mem_links.mp (ih.2 hi)
        exact mem_links.mpr ⟨hl.trans (Nat.lt_succ_self p),hr,ht⟩
      · exact mem_links.mpr ⟨Nat.lt_succ_self _,(mem_inter.mp hi).2,ih.1.2 (mem_inter.mp hi).1⟩

theorem walk_exists {n p : ℕ} {top : Bool} {R : Trace} {M : Mask} {K : Edges}
    (hR : ∀ i, R i ⊆ live n top i)
    (hm : M ⊆ live n top p ∧ M ⊆ touched R p) (hk : K ⊆ links R p) :
    ∃ T, Walk (live n top) R p M T K := by
  induction p generalizing M K with
  | zero =>
    have he : M = ∅ := by simpa [touched] using hm.2
    have he' : K = ∅ := by simpa [links] using hk
    subst M K
    exact ⟨[],Walk.start⟩
  | succ p ih =>
    let A := K.filter (fun z => z.1 < p)
    let J := (R p).filter (fun d => (p,d) ∈ K)
    have ha : A ⊆ links R p := by
      rintro ⟨i,d⟩ hd
      obtain ⟨hi,hl⟩ := mem_filter.mp hd
      exact mem_links.mpr ⟨hl,(mem_links.mp (hk hi)).2⟩
    have hj : J ⊆ R p := filter_subset _ _
    have ht : J ⊆ touched R p := fun d hd =>
      (mem_links.mp (hk (mem_filter.mp hd).2)).2.2
    have he : addClosures A p J = K := by
      ext ⟨i,d⟩
      rw [mem_addClosures]
      constructor
      · rintro (hi | ⟨rfl,hi⟩)
        · exact (mem_filter.mp hi).1
        · exact (mem_filter.mp hi).2
      · intro hi
        obtain ⟨hl,hr,_⟩ := mem_links.mp (hk hi)
        by_cases hp : i = p
        · subst i
          exact Or.inr ⟨rfl,mem_filter.mpr ⟨hr,hi⟩⟩
        · exact Or.inl (mem_filter.mpr ⟨hi,show i < p by omega⟩)
    obtain ⟨T,hw⟩ := ih ((prior_live_iff hR hm.1 hj).mpr ⟨hm.2,ht⟩) ha
    have hs := (step_iff (I := prior (R p) M J) (M := M) (O := M ∩ R p) hj).mpr ⟨rfl,rfl⟩
    have hw' := Walk.advance hw hs.1 hm.1
    rw [hs.2,he] at hw'
    exact ⟨_,hw'⟩

theorem walk_opens {L R : Trace} {p : ℕ} {M : Mask} {T T' : List Mask} {K K' : Edges}
    (w : Walk L R p M T K) (w' : Walk L R p M T' K') (he : K = K') : T = T' := by
  induction w generalizing T' K' with
  | start => cases w'; rfl
  | @advance p I O M T K w s h ih =>
    cases w' with
    | @advance _ I' O' _ T' K' w' s' h' =>
      obtain ⟨hk,hj⟩ := addClosures_inj (walk_valid w).2 (walk_valid w').2 he
      obtain ⟨hi,ho⟩ := (step_iff inter_subset_right).mp ⟨s,rfl⟩
      obtain ⟨hi',ho'⟩ := (step_iff inter_subset_right).mp ⟨s',hj.symm⟩
      have heI : I' = I := hi'.trans hi.symm
      rw [heI] at w'
      rw [ho,ho',ih w' hk]

theorem walk_closes {L R : Trace} {p : ℕ} {M M' : Mask} {T T' : List Mask} {K K' : Edges}
    (w : Walk L R p M T K) (w' : Walk L R p M' T' K') (he : T = T') :
    M = M' ∧ K = K' := by
  induction w generalizing M' T' K' with
  | start => cases w'; exact ⟨rfl,rfl⟩
  | @advance p I O M T K w s h ih =>
    cases w' with
    | @advance _ I' O' _ T' K' w' s' h' =>
      obtain ⟨ho,ht⟩ := List.cons.inj he
      obtain ⟨hi,hk⟩ := ih w' ht
      rw [s.2,s'.2,ho,hi,hk]
      exact ⟨rfl,rfl⟩

theorem one_walk_iff {n p : ℕ} {top : Bool} {R : Trace} {M : Mask} {K : Edges}
    (hR : ∀ i, R i ⊆ live n top i) :
    (∃! T, Walk (live n top) R p M T K) ↔
      (M ⊆ live n top p ∧ M ⊆ touched R p) ∧ K ⊆ links R p := by
  constructor
  · rintro ⟨_,w,_⟩
    exact walk_valid w
  · rintro ⟨hm,hk⟩
    obtain ⟨T,w⟩ := walk_exists hR hm hk
    exact ⟨T,w,fun _ w' => walk_opens w' w rfl⟩

def coefficient {n A : ℕ} (top : Bool) (F : Finset (Rows n A)) (M : Mask) : ℤ :=
  ∑ P ∈ F, sweep (live n top) (hits top P) A M

theorem coefficient_eq {n A : ℕ} (top : Bool) (F : Finset (Rows n A)) (M : Mask) :
    coefficient top F M =
      ((F.filter (fun P => Supported (live n top) (hits top P) A M)).card : ℤ) := by
  rw [coefficient, ← sum_boole]
  exact sum_congr rfl fun P _ => sweep_eq (hits_live top P) _ _

theorem coefficient_ne_zero {n A : ℕ} {top : Bool} {F : Finset (Rows n A)} {M : Mask}
    (h : coefficient top F M ≠ 0) :
    ∃ P ∈ F, Clean (hits top P) A ∧ M ⊆ live n top A ∧ M ⊆ touched (hits top P) A := by
  rw [coefficient_eq] at h
  by_contra hn
  have he : F.filter (fun P => Supported (live n top) (hits top P) A M) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro P hp
    exact hn ⟨P,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  simp [he] at h

def center (n a b : ℕ) : Mask := live n true a ∩ live n false b

def index (n : ℕ) (top : Bool) (p : ℕ) (d : Diag) : ℤ :=
  let c := col (physical n top p) d
  if d.1 = top then c else (n : ℤ) - 1 - c

def localLabel (n : ℕ) (top : Bool) (p : ℕ) (d : Diag) : Bool × ℤ :=
  (decide (d.1 = top), index n top p d)

def reflect (n : ℕ) (l : Bool × ℤ) : Bool × ℤ := (!l.1, (n : ℤ) - l.2)

theorem reflect_index {n a b : ℕ} (hn : a + b = n) (d : Diag) :
    localLabel n false b d = reflect n (localLabel n true a d) := by
  rcases d with ⟨s,t⟩
  cases s <;> simp [localLabel,reflect,index,col,physical] <;> omega

theorem index_bounds {n a b : ℕ} {d : Diag} (hn : a + b = n) (hd : d ∈ center n a b) :
    1 ≤ index n true a d ∧ index n true a d < n ∧
    1 ≤ index n false b d ∧ index n false b d < n := by
  rcases d with ⟨s,t⟩
  cases s <;> simp [center,live,mem_line,index,col,physical] at * <;> omega

theorem localLabel_injective (n : ℕ) (top : Bool) (p : ℕ) :
    Function.Injective (localLabel n top p) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  cases top <;> cases s <;> cases s' <;>
    simp [localLabel,index,col] at h ⊢ <;> omega

theorem reflected_mask {n a b : ℕ} (hn : a + b = n) (M : Mask) :
    M.image (localLabel n false b) = (M.image (localLabel n true a)).image (reflect n) ∧
    (M.image (localLabel n true a)).card = M.card ∧
    (M.image (localLabel n false b)).card = M.card := by
  refine ⟨?_, card_image_of_injective _ (localLabel_injective _ _ _),
    card_image_of_injective _ (localLabel_injective _ _ _)⟩
  rw [image_image]
  exact image_congr (fun d _ => reflect_index hn d)

theorem shared_subset {n a b : ℕ} (hn : a + b = n) (P : Rows n a) (Q : Rows n b) :
    touched (hits true P) a ∩ touched (hits false Q) b ⊆ center n a b := by
  rintro ⟨s,t⟩ hd
  obtain ⟨ht,hb⟩ := mem_inter.mp hd
  obtain ⟨i,hi,hi'⟩ := mem_touched.mp ht
  obtain ⟨j,hj,hj'⟩ := mem_touched.mp hb
  have hx := hits_live true P i hi'
  have hy := hits_live false Q j hj'
  cases s <;> simp [center,live,mem_line,col,physical] at hx hy ⊢ <;> omega

def DiagonalPair {n a b : ℕ} (P : Rows n a) (Q : Rows n b) : Prop :=
  Clean (hits true P) a ∧ Clean (hits false Q) b ∧
    Disjoint (touched (hits true P) a) (touched (hits false Q) b)

theorem pair_contribution {n a b : ℕ} (hn : a + b = n) (P : Rows n a) (Q : Rows n b) :
    (∑ M ∈ (center n a b).powerset, sign M *
      sweep (live n true) (hits true P) a M * sweep (live n false) (hits false Q) b M)
    = if DiagonalPair P Q then 1 else 0 := by
  by_cases hp : Clean (hits true P) a
  case neg => simp [sweep_eq (hits_live true P), Supported, DiagonalPair, hp]
  by_cases hq : Clean (hits false Q) b
  case neg => simp [sweep_eq (hits_live false Q), Supported, DiagonalPair, hq]
  let T := touched (hits true P) a ∩ touched (hits false Q) b
  have hT : T ⊆ center n a b := shared_subset hn P Q
  have hs : (∑ M ∈ (center n a b).powerset, sign M *
      sweep (live n true) (hits true P) a M * sweep (live n false) (hits false Q) b M)
      = ∑ M ∈ T.powerset, sign M := by
    have hf : (center n a b).powerset.filter (fun M => M ⊆ T) = T.powerset := by
      ext M
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨Subset.trans h hT,h⟩⟩
    rw [← hf,sum_filter]
    refine sum_congr rfl ?_
    intro M hM
    have ht : M ⊆ live n true a := Subset.trans (mem_powerset.mp hM) inter_subset_left
    have hb : M ⊆ live n false b := Subset.trans (mem_powerset.mp hM) inter_subset_right
    have hi : M ⊆ T ↔ M ⊆ touched (hits true P) a ∧ M ⊆ touched (hits false Q) b :=
      ⟨fun h => ⟨Subset.trans h inter_subset_left,Subset.trans h inter_subset_right⟩,
       fun h => subset_inter h.1 h.2⟩
    rw [sweep_eq (hits_live true P), sweep_eq (hits_live false Q)]
    by_cases h₁ : M ⊆ touched (hits true P) a <;>
      by_cases h₂ : M ⊆ touched (hits false Q) b <;>
        simp [Supported,hp,hq,ht,hb,hi,h₁,h₂]
  rw [hs,cancel]
  by_cases h : T = ∅ <;> simp [DiagonalPair,hp,hq,disjoint_iff_inter_eq_empty,← show
    T = touched (hits true P) a ∩ touched (hits false Q) b from rfl,h]

def join {n a b : ℕ} (F : Finset (Rows n a)) (G : Finset (Rows n b)) : ℤ :=
  ∑ M ∈ (center n a b).powerset, sign M * coefficient true F M * coefficient false G M

theorem join_eq {n a b : ℕ} (hn : a + b = n) (F : Finset (Rows n a))
    (G : Finset (Rows n b)) :
    join F G = (((F ×ˢ G).filter (fun z => DiagonalPair z.1 z.2)).card : ℤ) := by
  have h : ∀ M : Mask, sign M * coefficient true F M * coefficient false G M =
      ∑ z ∈ F ×ˢ G, sign M * sweep (live n true) (hits true z.1) a M *
        sweep (live n false) (hits false z.2) b M := by
    intro M
    rw [coefficient,coefficient,sum_product,mul_sum F,sum_mul]
    simp only [mul_sum]
  unfold join
  simp only [h]
  rw [sum_comm, ← sum_boole]
  exact sum_congr rfl fun z _ => pair_contribution hn z.1 z.2

noncomputable def columns {n A : ℕ} (P : Rows n A) : Finset (Fin n) :=
  univ.filter fun c => ∃ i, P i = some c

theorem mem_columns {n A : ℕ} {P : Rows n A} {c : Fin n} :
    c ∈ columns P ↔ ∃ i, P i = some c := by simp [columns]

def Rooks {n A : ℕ} (P : Rows n A) : Prop :=
  ∀ i j c, P i = some c → P j = some c → i = j

def Allowed {n A : ℕ} (U : ℤ → Fin n → Prop) (top : Bool) (P : Rows n A) : Prop :=
  ∀ i c, P i = some c → U (physical n top i.val) c

noncomputable def placements {n : ℕ} (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) :
    Finset (Rows n A) := univ.filter (fun P => Allowed U top P ∧ Rooks P)

def degree {n A : ℕ} (P : Rows n A) : ℕ :=
  (univ.filter fun i => (P i).isSome).card

theorem degree_eq {n A : ℕ} {P : Rows n A} (hr : Rooks P) :
    degree P = (columns P).card := by
  let f := fun (i : Fin A) (hi : i ∈ univ.filter (fun k => (P k).isSome)) =>
    (P i).get (mem_filter.mp hi).2
  have hf : ∀ i hi, P i = some (f i hi) := by
    intro i hi
    exact (Option.some_get _).symm
  refine card_bij f (fun i hi => mem_columns.mpr ⟨i,hf i hi⟩) ?_ ?_
  · intro i hi j hj he
    exact hr i j _ ((hf i hi).trans (congrArg some he)) (hf j hj)
  · intro c hc
    obtain ⟨i,hi⟩ := mem_columns.mp hc
    have hm : i ∈ univ.filter (fun k => (P k).isSome) := by simp [hi]
    exact ⟨i,hm,Option.some.inj ((hf i hm).symm.trans hi)⟩

def Compatible {n : ℕ} (k : ℕ) (C D : Finset (Fin n)) : Prop :=
  Disjoint C D ∧ C.card + D.card = k

noncomputable def explicitSum {n a b : ℕ} (F : Finset (Rows n a)) (G : Finset (Rows n b))
    (k : ℕ) : ℤ :=
  ∑ CD ∈ F.image columns ×ˢ G.image columns,
    if Compatible k CD.1 CD.2 then
      join (F.filter fun P => columns P = CD.1) (G.filter fun Q => columns Q = CD.2)
    else 0

theorem explicit_pairs {n a b : ℕ} (hn : a + b = n)
    (F : Finset (Rows n a)) (G : Finset (Rows n b)) (k : ℕ) :
    explicitSum F G k = (((F ×ˢ G).filter fun z =>
      Compatible k (columns z.1) (columns z.2) ∧ DiagonalPair z.1 z.2).card : ℤ) := by
  let key := fun z : Rows n a × Rows n b => (columns z.1,columns z.2)
  have hk : ∀ z ∈ F ×ˢ G, key z ∈ F.image columns ×ˢ G.image columns := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂⟩
  rw [explicitSum, ← sum_boole, ← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl ?_
  rintro ⟨C,D⟩ _
  have hf : (F ×ˢ G).filter (fun z => key z = (C,D)) =
      (F.filter fun P => columns P = C) ×ˢ (G.filter fun Q => columns Q = D) := by
    simp only [key, Prod.mk.injEq]
    exact filter_product (fun P => columns P = C) (fun Q => columns Q = D)
  rw [hf]
  change (if Compatible k C D then _ else _) = _
  by_cases hc : Compatible k C D
  · rw [if_pos hc, join_eq hn, ← sum_boole]
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    simp [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, hc]
  · rw [if_neg hc]
    symm
    refine sum_eq_zero ?_
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    simp [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, hc]

def up {a : ℕ} (b : ℕ) (i : Fin a) : Fin (a+b) := Fin.castAdd b i
def down {b : ℕ} (a : ℕ) (j : Fin b) : Fin (a+b) := Fin.natAdd a j.rev

theorem up_inj {a b : ℕ} {i j : Fin a} (h : up b i = up b j) : i = j :=
  Fin.ext (congrArg (@Fin.val (a+b)) h)

theorem down_inj {a b : ℕ} {i j : Fin b} (h : down a i = down a j) : i = j := by
  have he := congrArg Fin.val h
  simp [down,Fin.val_rev] at he
  exact Fin.ext (by omega)

theorem up_ne_down {a b : ℕ} (i : Fin a) (j : Fin b) : up b i ≠ down a j := by
  intro h
  have he := congrArg Fin.val h
  simp [up,down] at he
  omega

theorem row_cases {a b : ℕ} (r : Fin (a+b)) :
    (∃ i : Fin a, r = up b i) ∨ ∃ j : Fin b, r = down a j := by
  induction r using Fin.addCases with
  | left i => exact Or.inl ⟨i,rfl⟩
  | right j => exact Or.inr ⟨j.rev,by simp [down]⟩

def stack {n a b : ℕ} (P : Rows n a) (Q : Rows n b) : Rows n (a+b) :=
  Fin.append P (fun j => Q j.rev)

@[simp] theorem stack_up {n a b : ℕ} (P : Rows n a) (Q : Rows n b) (i : Fin a) :
    stack P Q (up b i) = P i := by simp [stack,up]

@[simp] theorem stack_down {n a b : ℕ} (P : Rows n a) (Q : Rows n b) (j : Fin b) :
    stack P Q (down a j) = Q j := by simp [stack,down]

theorem physical_down {n a b : ℕ} (hn : a + b = n) (j : Fin b) :
    physical n true (down a j).val = physical n false j.val := by
  simp [physical,down,Fin.val_rev]
  omega

theorem allowed_stack {n a b : ℕ} (hn : a + b = n) (U : ℤ → Fin n → Prop)
    (P : Rows n a) (Q : Rows n b) :
    Allowed U true (stack P Q) ↔ Allowed U true P ∧ Allowed U false Q := by
  constructor
  · intro h
    refine ⟨fun i c hc => h (up b i) c (by simpa using hc),?_⟩
    intro j c hc
    rw [← physical_down hn j]
    exact h _ c (by simpa using hc)
  · rintro ⟨hp,hq⟩ r c hc
    rcases row_cases r with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact hp i c (by simpa using hc)
    · rw [physical_down hn]
      exact hq j c (by simpa using hc)

theorem columns_stack {n a b : ℕ} (P : Rows n a) (Q : Rows n b) :
    columns (stack P Q) = columns P ∪ columns Q := by
  ext c
  simp only [mem_union,mem_columns]
  constructor
  · rintro ⟨r,h⟩
    rcases row_cases r with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inl ⟨i,by simpa using h⟩
    · exact Or.inr ⟨j,by simpa using h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨up b i,by simpa using h⟩
    · exact ⟨down a j,by simpa using h⟩

theorem rooks_stack {n a b : ℕ} (P : Rows n a) (Q : Rows n b) :
    Rooks (stack P Q) ↔ Rooks P ∧ Rooks Q ∧ Disjoint (columns P) (columns Q) := by
  constructor
  · intro h
    refine ⟨?_,?_,disjoint_left.mpr ?_⟩
    · intro i j c hi hj
      exact up_inj (h (up b i) (up b j) c (by simpa using hi) (by simpa using hj))
    · intro i j c hi hj
      exact down_inj (h (down a i) (down a j) c (by simpa using hi) (by simpa using hj))
    · intro c hc hd
      obtain ⟨i,hi⟩ := mem_columns.mp hc
      obtain ⟨j,hj⟩ := mem_columns.mp hd
      exact up_ne_down i j (h _ _ c (by simpa using hi) (by simpa using hj))
  · rintro ⟨hp,hq,hd⟩ i j c hi hj
    rcases row_cases i with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases row_cases j with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> simp only [stack_up,stack_down] at hi hj
    · exact congrArg (up b) (hp x y c hi hj)
    · exact False.elim (disjoint_left.mp hd (mem_columns.mpr ⟨x,hi⟩) (mem_columns.mpr ⟨y,hj⟩))
    · exact False.elim (disjoint_left.mp hd (mem_columns.mpr ⟨y,hj⟩) (mem_columns.mpr ⟨x,hi⟩))
    · exact congrArg (down a) (hq x y c hi hj)

theorem hits_fin {n A : ℕ} (top : Bool) (P : Rows n A) (i : Fin A) :
    hits top P i.val =
      match P i with
      | none => ∅
      | some c => through (physical n top i.val) c.val := by
  simp [hits,i.isLt]

theorem hits_up {n a b : ℕ} (P : Rows n a) (Q : Rows n b) (i : Fin a) :
    hits true (stack P Q) (up b i).val = hits true P i.val := by
  rw [hits_fin,hits_fin,stack_up]
  rfl

theorem hits_down {n a b : ℕ} (hn : a + b = n) (P : Rows n a) (Q : Rows n b) (j : Fin b) :
    hits true (stack P Q) (down a j).val = hits false Q j.val := by
  rw [hits_fin,hits_fin,stack_down,physical_down hn]

theorem clean_fin {A : ℕ} {R : Trace} :
    Clean R A ↔ ∀ i j : Fin A, i ≠ j → Disjoint (R i.val) (R j.val) := by
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with hl | hl
    · exact h _ _ hl j.isLt
    · exact (h _ _ hl i.isLt).symm
  · intro h i j hij hj
    exact h ⟨i,lt_trans hij hj⟩ ⟨j,hj⟩ (fun he => (ne_of_lt hij) (congrArg Fin.val he))

theorem shared_disjoint {a b : ℕ} {R S : Trace} :
    Disjoint (touched R a) (touched S b) ↔
      ∀ i : Fin a, ∀ j : Fin b, Disjoint (R i.val) (S j.val) := by
  constructor
  · intro h i j
    exact disjoint_left.mpr fun d hx hy =>
      disjoint_left.mp h (mem_touched.mpr ⟨_,i.isLt,hx⟩) (mem_touched.mpr ⟨_,j.isLt,hy⟩)
  · intro h
    refine disjoint_left.mpr ?_
    intro d hx hy
    obtain ⟨i,hi,hi'⟩ := mem_touched.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_touched.mp hy
    exact disjoint_left.mp (h ⟨i,hi⟩ ⟨j,hj⟩) hi' hj'

theorem clean_stack {n a b : ℕ} (hn : a + b = n) (P : Rows n a) (Q : Rows n b) :
    Clean (hits true (stack P Q)) (a+b) ↔ DiagonalPair P Q := by
  simp only [DiagonalPair,clean_fin,shared_disjoint]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      simpa only [hits_up] using h (up b i) (up b j) (fun he => hij (up_inj he))
    · intro i j hij
      simpa only [hits_down hn] using h (down a i) (down a j) (fun he => hij (down_inj he))
    · intro i j
      simpa only [hits_up,hits_down hn] using h (up b i) (down a j) (up_ne_down i j)
  · rintro ⟨hp,hq,hd⟩ i j hij
    rcases row_cases i with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases row_cases j with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
        simp only [hits_up,hits_down hn]
    · exact hp x y (fun he => hij (congrArg (up b) he))
    · exact hd x y
    · exact (hd y x).symm
    · exact hq x y (fun he => hij (congrArg (down a) he))

def Nonattacking {n : ℕ} (P : Rows n n) : Prop :=
  ∀ i j c d, i ≠ j → P i = some c → P j = some d →
    c ≠ d ∧ (c.val : ℤ) - i.val ≠ (d.val : ℤ) - j.val ∧
      (c.val : ℤ) + i.val ≠ (d.val : ℤ) + j.val

theorem through_disjoint (r s : ℤ) (c d : ℕ) :
    Disjoint (through r c) (through s d) ↔
      (c : ℤ) - r ≠ (d : ℤ) - s ∧ (c : ℤ) + r ≠ (d : ℤ) + s := by
  simp [through,eq_comm]

theorem nonattacking_iff {n : ℕ} (P : Rows n n) :
    Nonattacking P ↔ Rooks P ∧ Clean (hits true P) n := by
  rw [clean_fin]
  constructor
  · intro h
    constructor
    · intro i j c hi hj
      by_contra hn
      exact (h i j c c hn hi hj).1 rfl
    · intro i j hij
      rw [hits_fin,hits_fin]
      cases hi : P i with
      | none => simp
      | some c =>
        cases hj : P j with
        | none => simp
        | some d => exact (through_disjoint _ _ _ _).mpr (h i j c d hij hi hj).2
  · rintro ⟨hr,hd⟩ i j c d hij hi hj
    refine ⟨?_,?_⟩
    · intro he
      subst d
      exact hij (hr i j c hi hj)
    · have h := hd i j hij
      rw [hits_fin,hits_fin,hi,hj] at h
      exact (through_disjoint _ _ _ _).mp h

noncomputable def solutions {n : ℕ} (U : ℤ → Fin n → Prop) (k : ℕ) :
    Finset (Rows n n) :=
  univ.filter (fun P => Allowed U true P ∧ Nonattacking P ∧ degree P = k)

theorem stack_mem {a b k : ℕ} (U : ℤ → Fin (a+b) → Prop)
    (P : Rows (a+b) a) (Q : Rows (a+b) b) :
    stack P Q ∈ solutions U k ↔
      (P ∈ placements a U true ∧ Q ∈ placements b U false) ∧
      Compatible k (columns P) (columns Q) ∧ DiagonalPair P Q := by
  simp only [solutions,mem_filter,mem_univ,true_and,nonattacking_iff,
    allowed_stack rfl,clean_stack rfl,placements,Compatible]
  constructor
  · rintro ⟨⟨hp,hq⟩,⟨hr,hd⟩,hk⟩
    obtain ⟨hrp,hrq,hc⟩ := (rooks_stack P Q).mp hr
    rw [degree_eq hr,columns_stack,card_union_of_disjoint hc] at hk
    exact ⟨⟨⟨hp,hrp⟩,⟨hq,hrq⟩⟩,⟨hc,hk⟩,hd⟩
  · rintro ⟨⟨⟨hp,hrp⟩,⟨hq,hrq⟩⟩,⟨hc,hk⟩,hd⟩
    have hr := (rooks_stack P Q).mpr ⟨hrp,hrq,hc⟩
    refine ⟨⟨hp,hq⟩,⟨hr,hd⟩,?_⟩
    rw [degree_eq hr,columns_stack,card_union_of_disjoint hc,hk]

theorem explicit_count (a b k : ℕ) (U : ℤ → Fin (a+b) → Prop) :
    explicitSum (placements a U true) (placements b U false) k =
      ((solutions U k).card : ℤ) := by
  rw [explicit_pairs rfl]
  congr 1
  refine card_bij' (fun z _ => stack z.1 z.2)
    (fun P _ => (fun i => P (up b i),fun j => P (down a j))) ?_ ?_ ?_ ?_
  · intro z hz
    simpa only [stack_mem,mem_filter,mem_product] using hz
  · intro P hP
    simp only [mem_filter,mem_product]
    rw [← stack_mem]
    have he : stack (fun i => P (up b i)) (fun j => P (down a j)) = P := by
      funext i
      rcases row_cases i with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> simp
    rw [he]
    exact hP
  · intro z _
    exact Prod.ext (funext fun i => stack_up z.1 z.2 i) (funext fun j => stack_down z.1 z.2 j)
  · intro P _
    funext i
    rcases row_cases i with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> simp

end DP622.Support

/-! ## Propagation of cost bounds and feasibility for each slope -/

namespace DP622.Heritage
open Finset
noncomputable section

structure Costs where
  w : ℕ → ℝ
  h : ℕ → ℝ
  g : ℕ → ℝ
  e : ℕ → ℝ

structure LocalBound (n : ℕ) (W : Costs) : Prop where
  marks : ∀ i, 0 ≤ W.w i
  row : ∀ j, 2*j+1 ≤ n → 0 ≤ W.g j + W.e j
  close : ∀ c < n, ∀ j, 2*j+1 ≤ n →
    W.w (c+1+j) + W.w (n-c+j) ≤ W.h c + W.g j + W.e j

def sample (n : ℕ) (w h g e : ℝ → ℝ) : Costs where
  w i := w (i / (n : ℝ))
  h c := h (((c : ℝ) + 1/2) / n)
  g j := g (((j : ℝ) + 1/2) / n)
  e j := e (((j : ℝ) + 1/2) / n)

theorem local_of_real {n : ℕ} (hn : 0 < n) (w h g e : ℝ → ℝ)
    (hw : ∀ s, 0 ≤ s → 0 ≤ w s)
    (hr : ∀ y, 0 ≤ y → y ≤ 1/2 → 0 ≤ g y + e y)
    (h₂ : ∀ x, 0 ≤ x → x ≤ 1 → ∀ y, 0 ≤ y → y ≤ 1/2 →
      w (x+y) + w (1-x+y) ≤ h x + g y + e y) :
    LocalBound n (sample n w h g e) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmid (j : ℕ) (hj : 2*j+1 ≤ n) :
      0 ≤ ((j : ℝ)+1/2)/n ∧ ((j : ℝ)+1/2)/n ≤ 1/2 := by
    have hj' : 2*(j : ℝ)+1 ≤ n := by exact_mod_cast hj
    constructor
    · exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hn'.le
    · apply (div_le_iff₀ hn').mpr
      linarith
  constructor
  · intro i
    exact hw _ (div_nonneg (Nat.cast_nonneg i) hn'.le)
  · intro j hj
    exact hr _ (hmid j hj).1 (hmid j hj).2
  · intro c hc j hj
    have hc' : (c : ℝ) + 1 ≤ n := by exact_mod_cast (show c+1 ≤ n from hc)
    have hx : 0 ≤ ((c : ℝ)+1/2)/n :=
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c]) hn'.le
    have hx' : ((c : ℝ)+1/2)/n ≤ 1 := (div_le_iff₀ hn').mpr (by linarith)
    have hl : ((c+1+j : ℕ) : ℝ) / n = ((c : ℝ)+1/2)/n + ((j : ℝ)+1/2)/n := by
      push_cast
      ring
    have hr' : ((n-c+j : ℕ) : ℝ) / n = 1 - ((c : ℝ)+1/2)/n + ((j : ℝ)+1/2)/n := by
      rw [Nat.cast_add, Nat.cast_sub hc.le, add_div, sub_div, div_self hn'.ne']
      ring
    dsimp only [sample]
    rw [hl, hr']
    exact h₂ _ hx hx' _ (hmid j hj).1 (hmid j hj).2

structure Key where
  L : Finset ℕ
  R : Finset ℕ
  t : ℝ

def Key.valid (k : Key) (n : ℕ) : Prop :=
  (∀ i ∈ k.L, 0 < i ∧ i < n) ∧ (∀ i ∈ k.R, 0 < i ∧ i < n)

def advance (B : Finset ℕ) : Finset ℕ := B.image Nat.succ

def skip (k : Key) : Key := ⟨advance k.L, advance k.R, k.t⟩

def renew (B : Finset ℕ) (u : ℕ) (b : Bool) : Finset ℕ :=
  if b then insert (u+1) (advance (B.erase u)) else advance (B.erase u)

def play (n : ℕ) (h : ℕ → ℝ) (k : Key) (c : ℕ) (l r : Bool) : Key :=
  ⟨renew k.L c l, renew k.R (n-1-c) r, k.t + h c⟩

def sign (B : Finset ℕ) (u : ℕ) : ℤ := if u ∈ B then -1 else 1

inductive Step (n : ℕ) (h : ℕ → ℝ) : Key → Key → ℤ → Prop where
  | passRow (k : Key) (old : k.valid n) (next : (skip k).valid n) :
      Step n h k (skip k) 1
  | put (k : Key) (c : ℕ) (l r : Bool) (hc : c < n) (old : k.valid n)
      (next : (play n h k c l r).valid n) :
      Step n h k (play n h k c l r) (sign k.L c * sign k.R (n-1-c))

def total (f : ℕ → ℝ) (b : ℕ) := ∑ i ∈ range b, f i

def bill (n j : ℕ) (w : ℕ → ℝ) (B : Finset ℕ) := ∑ i ∈ B, w (n-i+j)

def charge (n j : ℕ) (w : ℕ → ℝ) (k : Key) :=
  bill n j w k.L + bill n j w k.R

def budget (n A p j : ℕ) (W : Costs) (D t : ℝ) :=
  total W.h n - t + total W.g (n-p+j) - total W.g j + D +
    total W.e (A-p+j) - total W.e j

def S (n A p : ℕ) (W : Costs) (D : ℝ) (k : Key) : Prop :=
  ∀ j ≤ p, charge n j W.w k ≤ budget n A p j W D k.t

def P (p : ℕ) (W : Costs) (D : ℝ) (k : Key) : Prop :=
  (∑ i ∈ k.L, W.w i) + (∑ i ∈ k.R, W.w i) ≤ k.t + total W.g p + D

theorem bill_advance {n : ℕ} {B : Finset ℕ} (hB : ∀ i ∈ B, i < n)
    (j : ℕ) (w : ℕ → ℝ) : bill n (j+1) w (advance B) = bill n j w B := by
  unfold bill advance
  rw [sum_image Nat.succ_injective.injOn]
  refine sum_congr rfl ?_
  intro i hi
  rw [show n-i.succ+(j+1) = n-i+j by have := hB i hi; omega]

theorem bill_renew {n : ℕ} {B : Finset ℕ} {w : ℕ → ℝ}
    (hB : ∀ i ∈ B, i < n) (hw : ∀ i, 0 ≤ w i) (j u : ℕ) (b : Bool) :
    bill n j w B ≤ bill n (j+1) w (renew B u b) + w (n-u+j) := by
  have sub : advance (B.erase u) ⊆ renew B u b := by
    cases b
    · exact Subset.rfl
    · exact subset_insert _ _
  have kept : bill n j w (B.erase u) ≤ bill n (j+1) w (renew B u b) := by
    have valid : ∀ i ∈ B.erase u, i < n := fun i hi => hB i (mem_of_mem_erase hi)
    rw [← bill_advance valid]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hw _)
  apply le_trans _ (add_le_add_left kept _)
  by_cases hu : u ∈ B
  · exact (sum_erase_add B (fun i => w (n-i+j)) hu).symm.le
  · rw [erase_eq_of_notMem hu]
    exact le_add_of_nonneg_right (hw _)

theorem charge_step {n j : ℕ} {W : Costs} {k k' : Key} {z : ℤ}
    (ok : LocalBound n W) (hj : 2*j+1 ≤ n) (edge : Step n W.h k k' z) :
    charge n j W.w k ≤ charge n (j+1) W.w k' + (k'.t-k.t) + W.g j + W.e j := by
  cases edge with
  | passRow old _ =>
    have hl := bill_advance (B := k.L) (n := n) (fun i hi => (old.1 i hi).2) j W.w
    have hr := bill_advance (B := k.R) (n := n) (fun i hi => (old.2 i hi).2) j W.w
    dsimp only [skip, charge]
    rw [hl, hr]
    linarith only [ok.row j hj]
  | put c l r hc old _ =>
    have hl := bill_renew (B := k.L) (n := n) (fun i hi => (old.1 i hi).2)
      ok.marks j c l
    have hr := bill_renew (B := k.R) (n := n) (fun i hi => (old.2 i hi).2)
      ok.marks j (n-1-c) r
    rw [show n-(n-1-c) = c+1 by omega] at hr
    dsimp only [play, charge]
    linarith only [hl, hr, ok.close c hc j hj]

theorem budget_step {n A p : ℕ} (hn : p < n) (hp : p < A)
    (j : ℕ) (W : Costs) (D t t' : ℝ) :
    budget n A (p+1) (j+1) W D t' + (t'-t) + W.g j + W.e j =
      budget n A p j W D t := by
  unfold budget
  rw [show n-(p+1)+(j+1) = n-p+j by omega, show A-(p+1)+(j+1) = A-p+j by omega]
  unfold total
  rw [sum_range_succ W.g j, sum_range_succ W.e j]
  ring

theorem inherits {n A p : ℕ} {W : Costs} {D : ℝ} {k k' : Key} {z : ℤ}
    (hA : A ≤ (n + 1) / 2) (hp : p < A) (ok : LocalBound n W)
    (edge : Step n W.h k k' z) (hs : S n A (p+1) W D k') : S n A p W D k := by
  intro j hj
  have lose := charge_step (j := j) ok (by omega) edge
  have exactBudget := budget_step (n := n) (by omega) hp j W D k.t k'.t
  linarith only [lose, exactBudget, hs (j+1) (by omega)]

theorem budget_center (n A j : ℕ) (W : Costs) (D t : ℝ) :
    budget n A A j W D t = total W.h n - t + total W.g (n-A+j) - total W.g j + D := by
  simp [budget]

def Fits (n p : ℕ) (C B : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ B, f i < n-p ∧ i + f i < n ∧ i + f i ∉ C) ∧
    Set.InjOn f ↑B ∧ Set.InjOn (fun i => i + f i) ↑B

theorem fits_advance {n p : ℕ} {C B B' : Finset ℕ}
    (survive : advance B ⊆ B') (next : Fits n (p+1) C B') : Fits n p C B := by
  obtain ⟨f, bound, times, cols⟩ := next
  have mem (i) (hi : i ∈ B) : i+1 ∈ B' := survive (mem_image.mpr ⟨i,hi,rfl⟩)
  refine ⟨fun i => f (i+1)+1, ?_, ?_, ?_⟩
  · intro i hi
    have := bound (i+1) (mem i hi)
    dsimp only
    rw [show i+(f (i+1)+1) = i+1+f (i+1) by omega]
    exact ⟨by omega, this.2⟩
  · intro i hi j hj h
    dsimp only at h
    exact Nat.succ.inj (times (mem i hi) (mem j hj) (Nat.succ.inj h))
  · intro i hi j hj h
    dsimp only at h
    apply Nat.succ.inj
    apply cols (mem i hi) (mem j hj)
    dsimp only
    omega

theorem fits_renew {n p u : ℕ} {C B : Finset ℕ} {b : Bool}
    (hp : p < n) (hu : u < n) (hf : u ∉ C)
    (next : Fits n (p+1) (insert u C) (renew B u b)) :
    Fits n p C B := by
  obtain ⟨f, bound, times, cols⟩ := next
  have mem (i) (hi : i ∈ B) (hne : i ≠ u) : i+1 ∈ renew B u b := by
    have sub : advance (B.erase u) ⊆ renew B u b := by
      cases b
      · exact Subset.rfl
      · exact subset_insert _ _
    exact sub (mem_image.mpr ⟨i,mem_erase.mpr ⟨hne,hi⟩,rfl⟩)
  let t (i : ℕ) := if i = u then 0 else f (i+1)+1
  have nz (i) (hi : i ∈ B) (hne : i ≠ u) : i + t i ≠ u := by
    have free := (bound _ (mem i hi hne)).2.2
    rw [mem_insert, not_or] at free
    simp only [t, if_neg hne]
    omega
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = u
    · subst i
      simpa [t] using And.intro (show 0 < n-p by omega) (And.intro hu hf)
    · obtain ⟨ht,hc,hfree⟩ := bound _ (mem i hi h)
      rw [mem_insert, not_or] at hfree
      rw [show t i = f (i+1)+1 by simp [t,h],
        show i+(f (i+1)+1) = i+1+f (i+1) by omega]
      exact ⟨by omega,hc,hfree.2⟩
  · intro i hi j hj h
    by_cases a : i = u
    · by_cases d : j = u
      · exact a.trans d.symm
      · simp [t,a,d] at h
    · by_cases d : j = u
      · simp [t,a,d] at h
      · simp only [t, if_neg a, if_neg d] at h
        exact Nat.succ.inj (times (mem i hi a) (mem j hj d) (Nat.succ.inj h))
  · intro i hi j hj h
    dsimp only at h
    by_cases a : i = u
    · by_cases d : j = u
      · exact a.trans d.symm
      · exact False.elim (nz j hj d (h.symm.trans (by simp [t,a])))
    · by_cases d : j = u
      · exact False.elim (nz i hi a (h.trans (by simp [t,d])))
      · simp only [t, if_neg a, if_neg d] at h
        apply Nat.succ.inj
        apply cols (mem i hi a) (mem j hj d)
        dsimp only
        omega

def reflect (n : ℕ) (C : Finset ℕ) := C.image (fun i => n-1-i)

def Domain (n A p : ℕ) (W : Costs) (D : ℝ) (C : Finset ℕ) (k : Key) : Prop :=
  S n A p W D k ∧ Fits n p C k.L ∧ Fits n p (reflect n C) k.R

inductive ExplicitStep (n : ℕ) (h : ℕ → ℝ) :
    Finset ℕ → Key → Finset ℕ → Key → ℤ → Prop where
  | passRow (C : Finset ℕ) (k : Key) (old : k.valid n) (next : (skip k).valid n) :
      ExplicitStep n h C k C (skip k) 1
  | put (C : Finset ℕ) (k : Key) (c : ℕ) (l r : Bool)
      (board : C ⊆ range n) (free : c ∉ C) (hc : c < n)
      (old : k.valid n) (next : (play n h k c l r).valid n) :
      ExplicitStep n h C k (insert c C) (play n h k c l r)
        (sign k.L c * sign k.R (n-1-c))

theorem ExplicitStep.edge {n : ℕ} {h : ℕ → ℝ} {C C' : Finset ℕ}
    {k k' : Key} {z : ℤ} (e : ExplicitStep n h C k C' k' z) :
    Step n h k k' z := by
  cases e with
  | passRow old next => exact .passRow k old next
  | put c l r _ _ hc old next => exact .put k c l r hc old next

theorem domain_inherits {n A p : ℕ} {W : Costs} {D : ℝ}
    {C C' : Finset ℕ} {k k' : Key} {z : ℤ}
    (hA : A ≤ (n + 1) / 2) (hp : p < A) (ok : LocalBound n W)
    (edge : ExplicitStep n W.h C k C' k' z)
    (hs : Domain n A (p+1) W D C' k') : Domain n A p W D C k := by
  refine ⟨inherits hA hp ok edge.edge hs.1, ?_⟩
  obtain ⟨_, hl, hr⟩ := hs
  cases edge with
  | passRow => exact ⟨fits_advance Subset.rfl hl, fits_advance Subset.rfl hr⟩
  | put c l r board free hc _ _ =>
    have inv : n-1-c ∉ reflect n C := by
      intro hx
      obtain ⟨i,hi,he⟩ := mem_image.mp hx
      have := mem_range.mp (board hi)
      exact free ((show i = c by omega) ▸ hi)
    rw [reflect, image_insert] at hr
    exact ⟨fits_renew (by omega) hc free hl,
      fits_renew (u := n-1-c) (by omega) (by omega) inv hr⟩

def diagL (c : ℕ → ℕ) (i : ℕ) := c i + 1 + i
def diagR (n : ℕ) (c : ℕ → ℕ) (i : ℕ) := n - c i + i

structure Clean (n p : ℕ) (s : Finset ℕ) (c : ℕ → ℕ) : Prop where
  rows : s ⊆ range p
  board : ∀ i ∈ s, c i < n
  left : Set.InjOn (diagL c) ↑s
  right : Set.InjOn (diagR n c) ↑s

def Supported (n p : ℕ) (W : Costs) (k : Key) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℕ), Clean n p s c ∧
    k.L ⊆ s.image (diagL c) ∧ k.R ⊆ s.image (diagR n c) ∧
    k.t = ∑ i ∈ s, W.h (c i)

structure PieceBound (n : ℕ) (W : Costs) (a : ℕ → ℝ) : Prop where
  marks : ∀ i, 0 ≤ W.w i
  row : ∀ i < n, 0 ≤ W.g i
  diag : ∀ i, 0 ≤ a i
  piece : ∀ c < n, ∀ i < n, W.w (c+1+i) + W.w (n-c+i) ≤
    W.h c + W.g i + a (c+1+i) + a (n-c+i)

def labels (n : ℕ) := (range (2*n)).erase 0

def diagBudget (n : ℕ) (a : ℕ → ℝ) := 2 * ∑ i ∈ labels n, a i

theorem piece_of_real {n : ℕ} (hn : 0 < n) (w h g e a : ℝ → ℝ)
    (hw : ∀ s, 0 ≤ s → 0 ≤ w s) (ha : ∀ s, 0 ≤ s → 0 ≤ a s)
    (hg : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ g y)
    (h₁ : ∀ x, 0 ≤ x → x ≤ 1 → ∀ y, 0 ≤ y → y ≤ 1 →
      w (x+y) + w (1-x+y) ≤ h x + g y + a (x+y) + a (1-x+y)) :
    PieceBound n (sample n w h g e) (fun i => a (i / (n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have cell (i : ℕ) (hi : i < n) :
      0 ≤ ((i : ℝ)+1/2)/n ∧ ((i : ℝ)+1/2)/n ≤ 1 := by
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i+1 ≤ n from hi)
    constructor
    · exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) hn'.le
    · apply (div_le_iff₀ hn').mpr
      linarith
  constructor
  · intro i
    exact hw _ (div_nonneg (Nat.cast_nonneg i) hn'.le)
  · intro i hi
    exact hg _ (cell i hi).1 (cell i hi).2
  · intro i
    exact ha _ (div_nonneg (Nat.cast_nonneg i) hn'.le)
  · intro c hc j hj
    have hl : ((c+1+j : ℕ) : ℝ) / n = ((c : ℝ)+1/2)/n + ((j : ℝ)+1/2)/n := by
      push_cast
      ring
    have hr : ((n-c+j : ℕ) : ℝ) / n = 1 - ((c : ℝ)+1/2)/n + ((j : ℝ)+1/2)/n := by
      rw [Nat.cast_add, Nat.cast_sub hc.le, add_div, sub_div, div_self hn'.ne']
      ring
    dsimp only [sample]
    rw [hl, hr]
    exact h₁ _ (cell c hc).1 (cell c hc).2 _ (cell j hj).1 (cell j hj).2

theorem marks_le {s B : Finset ℕ} {f : ℕ → ℕ} {w : ℕ → ℝ}
    (j : ℕ) (hw : ∀ i, 0 ≤ w i) (inj : Set.InjOn f ↑s) (sub : B ⊆ s.image f) :
    (∑ i ∈ B, w (i+j)) ≤ ∑ t ∈ s, w (f t+j) := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => w (i+j)) sub
    (fun _ _ _ => hw _)
  rw [sum_image inj] at h
  exact h

theorem extra_le {n : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} {a : ℕ → ℝ}
    (j : ℕ) (ha : ∀ i, 0 ≤ a i) (inj : Set.InjOn f ↑s)
    (rangeOK : ∀ i ∈ s, 0 < f i+j ∧ f i+j < 2*n) :
    ∑ i ∈ s, a (f i+j) ≤ ∑ u ∈ labels n, a u := by
  have inj' : Set.InjOn (fun i => f i+j) ↑s :=
    fun _ hi _ ht he => inj hi ht (Nat.add_right_cancel he)
  have sub : s.image (fun i => f i+j) ⊆ labels n := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨(rangeOK i hi).1.ne',mem_range.mpr (rangeOK i hi).2⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := a) sub (fun _ _ _ => ha _)
  rw [sum_image inj'] at h
  exact h

theorem shifted_bound {n p j : ℕ} {W : Costs} {a : ℕ → ℝ}
    {s L R : Finset ℕ} {c : ℕ → ℕ}
    (hp : p+j ≤ n) (ok : PieceBound n W a) (clean : Clean n p s c)
    (hl : L ⊆ s.image (diagL c)) (hr : R ⊆ s.image (diagR n c)) :
    (∑ i ∈ L, W.w (i+j)) + (∑ i ∈ R, W.w (i+j)) ≤
      (∑ i ∈ s, W.h (c i)) + total W.g (p+j) - total W.g j + diagBudget n a := by
  have hl' := marks_le j ok.marks clean.left hl
  have hr' := marks_le j ok.marks clean.right hr
  have both (i : ℕ) (hi : i ∈ s) := And.intro (mem_range.mp (clean.rows hi)) (clean.board i hi)
  have el := extra_le (n := n) j ok.diag clean.left (by
    intro i hi
    have := both i hi
    unfold diagL
    omega)
  have er := extra_le (n := n) j ok.diag clean.right (by
    intro i hi
    have := both i hi
    unfold diagR
    omega)
  have row : (∑ i ∈ s, W.g (i+j)) ≤ total W.g (p+j) - total W.g j := by
    unfold total
    rw [Nat.add_comm p j, sum_range_add, add_sub_cancel_left]
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i => W.g (i+j))
      clean.rows (fun i hi _ => ok.row _ (by have := mem_range.mp hi; omega))
    simpa only [Nat.add_comm j] using h
  have pieces : (∑ i ∈ s, (W.w (diagL c i+j) + W.w (diagR n c i+j))) ≤
      ∑ i ∈ s, (W.h (c i) + W.g (i+j) + a (diagL c i+j) + a (diagR n c i+j)) := by
    apply sum_le_sum
    intro i hi
    have h := ok.piece (c i) (clean.board i hi) (i+j) (by have := both i hi; omega)
    simpa only [diagL, diagR, Nat.add_assoc] using h
  simp only [sum_add_distrib] at pieces
  unfold diagBudget
  linarith only [hl',hr',el,er,row,pieces]

theorem supported_P {n p : ℕ} {W : Costs} {a : ℕ → ℝ} {k : Key}
    (hp : p ≤ n) (ok : PieceBound n W a) (support : Supported n p W k) :
    P p W (diagBudget n a) k := by
  obtain ⟨s,c,clean,hl,hr,ht⟩ := support
  have huv := shifted_bound (j := 0) hp ok clean hl hr
  unfold P
  rw [ht]
  simpa [total] using huv

theorem fits_of_rows {n A : ℕ} {s C B : Finset ℕ} {f : ℕ → ℕ}
    (rows : s ⊆ range (n-A)) (inj : Set.InjOn f ↑s)
    (board : ∀ t ∈ s, f t < n) (free : ∀ t ∈ s, f t ∉ C)
    (hits : ∀ i ∈ B, ∃ t ∈ s, f t = i+t) :
    Fits n A C B := by
  let time (i : ℕ) := if hi : i ∈ B then Classical.choose (hits i hi) else 0
  have spec (i : ℕ) (hi : i ∈ B) : time i ∈ s ∧ f (time i) = i+time i := by
    simp only [time, dif_pos hi]
    exact Classical.choose_spec (hits i hi)
  refine ⟨time, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨ht,he⟩ := spec i hi
    rw [← he]
    exact ⟨mem_range.mp (rows ht),board _ ht,free _ ht⟩
  · intro i hi j hj he
    have hu := (spec i hi).2
    rw [he, (spec j hj).2] at hu
    exact (Nat.add_right_cancel hu).symm
  · intro i hi j hj he
    dsimp only at he
    have he' := (spec i hi).2.trans (he.trans (spec j hj).2.symm)
    have ht := inj (spec i hi).1 (spec j hj).1 he'
    rw [ht] at he
    exact Nat.add_right_cancel he

theorem cols_le {n : ℕ} {s C : Finset ℕ} {c : ℕ → ℕ} {h : ℕ → ℝ}
    (hh : ∀ i < n, 0 ≤ h i) (hc : C ⊆ range n)
    (board : ∀ t ∈ s, c t < n) (inj : Set.InjOn c ↑s) (free : ∀ t ∈ s, c t ∉ C) :
    (∑ i ∈ C, h i) + (∑ t ∈ s, h (c t)) ≤ total h n := by
  have disj : Disjoint C (s.image c) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi'
    exact free t ht hi
  have sub : C ∪ s.image c ⊆ range n := by
    intro i hi
    rcases mem_union.mp hi with h₁ | h₂
    · exact hc h₁
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h₂
      exact mem_range.mpr (board t ht)
  rw [← sum_image inj, ← sum_union disj]
  exact sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hh i (mem_range.mp hi))

theorem S_center {n A : ℕ} {W : Costs} {a : ℕ → ℝ} {k : Key}
    {s : Finset ℕ} {c : ℕ → ℕ}
    (hA : A ≤ n) (ok : PieceBound n W a) (hk : k.valid n)
    (clean : Clean n (n-A) s c)
    (ht : k.t + (∑ i ∈ s, W.h (c i)) ≤ total W.h n)
    (hl : k.L.image (fun i => n-i) ⊆ s.image (diagR n c))
    (hr : k.R.image (fun i => n-i) ⊆ s.image (diagL c)) :
    S n A A W (diagBudget n a) k := by
  have mirror {B : Finset ℕ} (hB : ∀ i ∈ B, 0 < i ∧ i < n) :
      Set.InjOn (fun i => n-i) ↑B := by
    intro i hi j hj he
    have := hB i hi
    have := hB j hj
    dsimp only at he
    omega
  intro j hj
  have h := shifted_bound (j := j) (by omega) ok clean hr hl
  rw [sum_image (mirror hk.2), sum_image (mirror hk.1)] at h
  rw [budget_center]
  unfold charge bill
  linarith only [ht,h]

theorem domain_center {n A : ℕ} {W : Costs} {a : ℕ → ℝ} {C : Finset ℕ} {k : Key}
    {s : Finset ℕ} {c : ℕ → ℕ}
    (hA : A ≤ n) (ok : PieceBound n W a) (hh : ∀ i < n, 0 ≤ W.h i)
    (hk : k.valid n) (hc : C ⊆ range n) (ht : k.t = ∑ i ∈ C, W.h i)
    (clean : Clean n (n-A) s c) (inj : Set.InjOn c ↑s) (free : ∀ i ∈ s, c i ∉ C)
    (hl : k.L.image (fun i => n-i) ⊆ s.image (diagR n c))
    (hr : k.R.image (fun i => n-i) ⊆ s.image (diagL c)) :
    Domain n A A W (diagBudget n a) C k := by
  refine ⟨S_center hA ok hk clean ?_ hl hr, ?_, ?_⟩
  · rw [ht]
    exact cols_le hh hc clean.board inj free
  · refine fits_of_rows clean.rows inj clean.board free ?_
    intro i hi
    obtain ⟨t,ht',he⟩ := mem_image.mp (hl (mem_image.mpr ⟨i,hi,rfl⟩))
    have := hk.1 i hi
    have := clean.board t ht'
    unfold diagR at he
    exact ⟨t,ht',by omega⟩
  · let f (t : ℕ) := n-1-c t
    have inj' : Set.InjOn f ↑s := by
      intro i hi j hj he
      have := clean.board i hi
      have := clean.board j hj
      unfold f at he
      exact inj hi hj (by omega)
    have board (t) (ht' : t ∈ s) : f t < n := by
      have := clean.board t ht'
      unfold f
      omega
    have free' (t) (ht' : t ∈ s) : f t ∉ reflect n C := by
      intro mem
      obtain ⟨u,hu,he⟩ := mem_image.mp mem
      have := clean.board t ht'
      have := mem_range.mp (hc hu)
      unfold f at he
      exact free t ht' ((show u = c t by omega) ▸ hu)
    refine fits_of_rows clean.rows inj' board free' ?_
    intro i hi
    obtain ⟨t,ht',he⟩ := mem_image.mp (hr (mem_image.mpr ⟨i,hi,rfl⟩))
    have := hk.2 i hi
    have := clean.board t ht'
    unfold diagL at he
    exact ⟨t,ht',by unfold f; omega⟩

section Signed

variable {K : Type} {A : ℕ} {init : K → ℤ}
    {prev : ℕ → K → List (K × ℤ)} {dom test : ℕ → K → Prop}

open scoped Classical in

def run (init : K → ℤ) (prev : ℕ → K → List (K × ℤ))
    (keep : ℕ → K → Prop) : ℕ → K → ℤ
  | 0, k => if keep 0 k then init k else 0
  | p+1, k =>
    if keep (p+1) k then
      ((prev p k).map fun e => e.2 * run init prev keep p e.1).sum
    else 0

theorem prune_eq
    (hered : ∀ p < A, ∀ k, dom (p+1) k → ∀ e ∈ prev p k, dom p e.1)
    (safe : ∀ p ≤ A, ∀ k, dom p k → ¬test p k →
      run init prev (fun _ _ => True) p k = 0)
    {p : ℕ} (hp : p ≤ A) {k : K} (hk : dom p k) :
    run init prev (fun i a => dom i a ∧ test i a) p k =
      run init prev (fun _ _ => True) p k := by
  induction p generalizing k with
  | zero =>
    by_cases h : test 0 k
    · simp [run, hk, h]
    · rw [safe 0 hp k hk h]
      simp [run, h]
  | succ p ih =>
    by_cases h : test (p+1) k
    · simp only [run, hk, h, and_self, if_true]
      congr 1
      apply List.map_congr_left
      intro e he
      rw [ih (by omega) (hered p hp k hk e he)]
    · rw [safe (p+1) hp k hk h]
      simp [run, h]

theorem prune_S {n : ℕ} {W : Costs} {D : ℝ} (key : K → Key)
    (hA : A ≤ (n+1)/2) (ok : LocalBound n W)
    (edges : ∀ p < A, ∀ k, ∀ e ∈ prev p k, Step n W.h (key e.1) (key k) e.2)
    (needP : ∀ p ≤ A, ∀ k, run init prev (fun _ _ => True) p k ≠ 0 →
      P p W D (key k))
    {p : ℕ} (hp : p ≤ A) {k : K} (hk : S n A p W D (key k)) :
    run init prev (fun i a => S n A i W D (key a) ∧ P i W D (key a)) p k =
      run init prev (fun _ _ => True) p k := by
  refine prune_eq (dom := fun i a => S n A i W D (key a))
    (test := fun i a => P i W D (key a)) ?_ ?_ hp hk
  · intro i hi a hs e he
    exact inherits hA hi ok (edges i hi a e he) hs
  · intro i hi a _ hfail
    by_contra hn
    exact hfail (needP i hi a hn)

theorem prune_projected {n : ℕ} {W : Costs} {a : ℕ → ℝ} (key : K → Key)
    (hA : A ≤ (n+1)/2) (ok : LocalBound n W) (piece : PieceBound n W a)
    (edges : ∀ p < A, ∀ k, ∀ e ∈ prev p k, Step n W.h (key e.1) (key k) e.2)
    (support : ∀ p ≤ A, ∀ k, run init prev (fun _ _ => True) p k ≠ 0 →
      Supported n p W (key k))
    {p : ℕ} (hp : p ≤ A) {k : K} (hk : S n A p W (diagBudget n a) (key k)) :
    run init prev (fun i b => S n A i W (diagBudget n a) (key b) ∧
      P i W (diagBudget n a) (key b)) p k =
      run init prev (fun _ _ => True) p k := by
  refine prune_S key hA ok edges ?_ hp hk
  intro i hi b hb
  exact supported_P (by omega) piece (support i hi b hb)

theorem prune_explicit {n : ℕ} {W : Costs} {a : ℕ → ℝ}
    (used : K → Finset ℕ) (key : K → Key)
    (hA : A ≤ (n+1)/2) (ok : LocalBound n W) (piece : PieceBound n W a)
    (edges : ∀ p < A, ∀ k, ∀ e ∈ prev p k,
      ExplicitStep n W.h (used e.1) (key e.1) (used k) (key k) e.2)
    (support : ∀ p ≤ A, ∀ k, run init prev (fun _ _ => True) p k ≠ 0 →
      Supported n p W (key k))
    {p : ℕ} (hp : p ≤ A) {k : K}
    (hk : Domain n A p W (diagBudget n a) (used k) (key k)) :
    run init prev (fun i b => Domain n A i W (diagBudget n a) (used b) (key b) ∧
      P i W (diagBudget n a) (key b)) p k =
      run init prev (fun _ _ => True) p k := by
  refine prune_eq (dom := fun i b => Domain n A i W (diagBudget n a) (used b) (key b))
    (test := fun i b => P i W (diagBudget n a) (key b)) ?_ ?_ hp hk
  · intro i hi b hd e he
    exact domain_inherits hA hi ok (edges i hi b e he) hd
  · intro i hi b _ hfail
    by_contra hn
    exact hfail (supported_P (by omega) piece (support i hi b hn))

end Signed

theorem combined {n A p : ℕ} {W : Costs} {D : ℝ} {k : Key}
    (past : P p W D k) (future : S n A p W D k) :
    (∑ i ∈ k.L, (W.w i + W.w (n-i))) + (∑ i ∈ k.R, (W.w i + W.w (n-i))) ≤
      total W.h n + total W.g p + total W.g (n-p) + 2*D + total W.e (A-p) := by
  have h := future 0 (Nat.zero_le p)
  unfold P at past
  have zero (f : ℕ → ℝ) : total f 0 = 0 := by simp [total]
  simp only [charge, bill, budget, Nat.add_zero, zero] at h
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [past,h]

end

end DP622.Heritage

/-! ## Which tests preserve the signed sum -/

namespace DP622.Support

open Finset
open scoped Classical

def Back {n A : ℕ} (D : Guard n) (top : Bool) (P : Rows n A) : Prop :=
  ∀ p < A, ∀ M J, M ⊆ live n top (p+1) → M ⊆ touched (hits top P) (p+1) →
    D top P (p+1) M → J ⊆ hits top P p →
    prior (hits top P p) M J ⊆ live n top p →
    prior (hits top P p) M J ⊆ touched (hits top P) p →
    D top P p (prior (hits top P p) M J)

def Pays {n A : ℕ} (B : Guard n) (top : Bool) (P : Rows n A) : Prop :=
  ∀ p ≤ A, ∀ M, Supported (live n top) (hits top P) p M → B top P p M

def CenterOK {n a b : ℕ} (D : Guard n) (P : Rows n a) (Q : Rows n b) : Prop :=
  ∀ M, Supported (live n true) (hits true P) a M →
    Supported (live n false) (hits false Q) b M →
    D true P a M ∧ D false Q b M

theorem guarded_possible {n A : ℕ} {D B : Guard n} {top : Bool} {P : Rows n A}
    {p : ℕ} {M : Mask} (h : guardedSweep D B top P p M ≠ 0) :
    M ⊆ live n top p ∧ M ⊆ touched (hits top P) p := by
  induction p generalizing M with
  | zero =>
    rw [guardedSweep] at h
    split at h
    · rename_i ht
      rw [ht.2.2]
      exact ⟨empty_subset _,empty_subset _⟩
    · contradiction
  | succ p ih =>
    rw [guardedSweep] at h
    split at h
    case isFalse => contradiction
    rename_i ht
    refine ⟨ht.2.2,?_⟩
    by_contra hn
    apply h
    refine sum_eq_zero ?_
    intro J hJ
    have hz : guardedSweep D B top P p (prior (hits top P p) M J) = 0 := by
      by_contra hne
      exact hn (((prior_live_iff (hits_live top P) ht.2.2
        (mem_powerset.mp hJ)).mp (ih hne)).1)
    rw [hz,mul_zero]

theorem guarded_eq {n A : ℕ} {D B : Guard n} {top : Bool} {P : Rows n A}
    (hback : Back D top P) (hpaid : Pays B top P) {p : ℕ} (hp : p ≤ A) (M : Mask) :
    guardedSweep D B top P p M =
      if D top P p M then sweep (live n top) (hits top P) p M else 0 := by
  induction p generalizing M with
  | zero =>
    have hc : Clean (hits top P) 0 := by intro i j _ h; omega
    by_cases hm : M = ∅
    · subst M
      have hb := hpaid 0 hp ∅ ⟨hc,empty_subset _,empty_subset _⟩
      simp [guardedSweep,sweep,hb]
    · simp [guardedSweep,sweep,hm]
  | succ p ih =>
    by_cases hd : D top P (p+1) M
    case neg => simp [guardedSweep,hd]
    rw [if_pos hd]
    by_cases hm : M ⊆ live n top (p+1) ∧ M ⊆ touched (hits top P) (p+1)
    case neg =>
      have hz : guardedSweep D B top P (p+1) M = 0 := by
        by_contra h
        exact hm (guarded_possible h)
      rw [hz,sweep_eq (hits_live top P)]
      simp [Supported,hm]
    by_cases hb : B top P (p+1) M
    case neg =>
      have hs := mt (hpaid _ hp M) hb
      rw [sweep_eq (hits_live top P),if_neg hs]
      simp [guardedSweep,hb]
    rw [guardedSweep,if_pos ⟨hd,hb,hm.1⟩,sweep,if_pos hm.1]
    refine sum_congr rfl ?_
    intro J hJ
    rw [ih (by omega)]
    by_cases hl : prior (hits top P p) M J ⊆ live n top p ∧
        prior (hits top P p) M J ⊆ touched (hits top P) p
    · rw [if_pos (hback p hp M J hm.1 hm.2 hd (mem_powerset.mp hJ) hl.1 hl.2)]
    · rw [sweep_eq (hits_live top P)]
      simp [Supported,hl]

noncomputable def guardedCoeff {n A : ℕ} (D B : Guard n) (top : Bool)
    (F : Finset (Rows n A)) (M : Mask) : ℤ :=
  ∑ P ∈ F, guardedSweep D B top P A M

noncomputable def guardedJoin {n a b : ℕ} (D B : Guard n)
    (F : Finset (Rows n a)) (G : Finset (Rows n b)) : ℤ :=
  ∑ M ∈ (center n a b).powerset, sign M *
    guardedCoeff D B true F M * guardedCoeff D B false G M

noncomputable def guardedExplicit {n a b : ℕ} (D B : Guard n)
    (F : Finset (Rows n a)) (G : Finset (Rows n b)) (k : ℕ) : ℤ :=
  ∑ CD ∈ F.image columns ×ˢ G.image columns,
    if Compatible k CD.1 CD.2 then
      guardedJoin D B (F.filter fun P => columns P = CD.1) (G.filter fun Q => columns Q = CD.2)
    else 0

theorem guarded_product {n a b : ℕ} {D B : Guard n}
    {P : Rows n a} {Q : Rows n b} (M : Mask)
    (hp : Back D true P ∧ Pays B true P) (hq : Back D false Q ∧ Pays B false Q)
    (hc : CenterOK D P Q) :
    guardedSweep D B true P a M * guardedSweep D B false Q b M =
      sweep (live n true) (hits true P) a M * sweep (live n false) (hits false Q) b M := by
  rw [guarded_eq hp.1 hp.2 le_rfl, guarded_eq hq.1 hq.2 le_rfl,
      sweep_eq (hits_live true P),sweep_eq (hits_live false Q)]
  by_cases h₁ : Supported (live n true) (hits true P) a M
  case neg => simp [h₁]
  by_cases h₂ : Supported (live n false) (hits false Q) b M
  case neg => simp [h₂]
  obtain ⟨hl,hr⟩ := hc M h₁ h₂
  rw [if_pos hl,if_pos hr]

theorem guarded_join_eq {n a b : ℕ} {D B : Guard n}
    (F : Finset (Rows n a)) (G : Finset (Rows n b))
    (hf : ∀ P ∈ F, Back D true P ∧ Pays B true P)
    (hg : ∀ Q ∈ G, Back D false Q ∧ Pays B false Q)
    (hc : ∀ P ∈ F, ∀ Q ∈ G, CenterOK D P Q) :
    guardedJoin D B F G = join F G := by
  unfold guardedJoin join
  refine sum_congr rfl ?_
  intro M _
  rw [mul_assoc, mul_assoc (sign M) (coefficient true F M)]
  apply congrArg (fun z : ℤ => sign M * z)
  rw [guardedCoeff,guardedCoeff,coefficient,coefficient,sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro P hp
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun Q hq => guarded_product M (hf P hp) (hg Q hq) (hc P hp Q hq)

theorem guarded_explicit_eq {n a b : ℕ} {D B : Guard n}
    (F : Finset (Rows n a)) (G : Finset (Rows n b)) (k : ℕ)
    (hf : ∀ P ∈ F, Back D true P ∧ Pays B true P)
    (hg : ∀ Q ∈ G, Back D false Q ∧ Pays B false Q)
    (hc : ∀ P ∈ F, ∀ Q ∈ G, Disjoint (columns P) (columns Q) → CenterOK D P Q) :
    guardedExplicit D B F G k = explicitSum F G k := by
  unfold guardedExplicit explicitSum
  refine sum_congr rfl ?_
  intro CD _
  by_cases ht : Compatible k CD.1 CD.2
  case neg => rw [if_neg ht,if_neg ht]
  rw [if_pos ht,if_pos ht]
  refine guarded_join_eq _ _ (fun P hP => hf P (mem_filter.mp hP).1)
    (fun Q hQ => hg Q (mem_filter.mp hQ).1) ?_
  intro P hP Q hQ
  obtain ⟨hp,he⟩ := mem_filter.mp hP
  obtain ⟨hq,he'⟩ := mem_filter.mp hQ
  apply hc P hp Q hq
  rw [he,he']
  exact ht.1

theorem guarded_count_sides (a b k : ℕ) (U : ℤ → Fin (a+b) → Prop) (D B : Guard (a+b))
    (hf : ∀ P : Rows (a+b) a, Rooks P → Back D true P ∧ Pays B true P)
    (hg : ∀ Q : Rows (a+b) b, Rooks Q → Back D false Q ∧ Pays B false Q)
    (hc : ∀ (P : Rows (a+b) a) (Q : Rows (a+b) b),
      Rooks P → Rooks Q → Disjoint (columns P) (columns Q) → CenterOK D P Q) :
    guardedExplicit D B (placements a U true) (placements b U false) k =
      ((solutions U k).card : ℤ) := by
  rw [← explicit_count a b k U]
  exact guarded_explicit_eq _ _ k
    (fun P hp => hf P (mem_filter.mp hp).2.2)
    (fun Q hq => hg Q (mem_filter.mp hq).2.2)
    (fun P hp Q hq => hc P Q (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2)

theorem guarded_count (a b k : ℕ) (U : ℤ → Fin (a+b) → Prop) (D B : Guard (a+b))
    (hback : ∀ {A}, A = a ∨ A = b → ∀ top (P : Rows (a+b) A), Rooks P → Back D top P)
    (hpaid : ∀ {A}, A = a ∨ A = b → ∀ top (P : Rows (a+b) A), Rooks P → Pays B top P)
    (hcenter : ∀ (P : Rows (a+b) a) (Q : Rows (a+b) b),
      Rooks P → Rooks Q → Disjoint (columns P) (columns Q) → CenterOK D P Q) :
    guardedExplicit D B (placements a U true) (placements b U false) k =
      ((solutions U k).card : ℤ) := by
  exact guarded_count_sides a b k U D B
    (fun P hr => ⟨hback (Or.inl rfl) true P hr,hpaid (Or.inl rfl) true P hr⟩)
    (fun Q hr => ⟨hback (Or.inr rfl) false Q hr,hpaid (Or.inr rfl) false Q hr⟩)
    hcenter

end DP622.Support

/-! ## From a row assignment to two sets of oriented diagonal indices -/

namespace DP622.Heritage
open Finset
noncomputable section

def toKey (n : ℕ) (top : Bool) (p : ℕ) (M : Support.Mask) (t : ℝ) : Key where
  L := (M.filter fun d => d.1 = top).image (fun d => (Support.index n top p d).toNat)
  R := (M.filter fun d => d.1 ≠ top).image (fun d => (Support.index n top p d).toNat)
  t := t

variable {n p : ℕ} {top : Bool}

def ages (P : Support.Rows n p) : Finset ℕ :=
  (range p).filter fun i => ∃ r : Fin p, ∃ c : Fin n, r.val + 1 + i = p ∧ P r = some c

def column (P : Support.Rows n p) (i : ℕ) : ℕ :=
  if hi : i < p then ((P ⟨p-1-i,by omega⟩).map Fin.val).getD 0 else 0

def cost (W : Costs) (P : Support.Rows n p) := ∑ i ∈ ages P, W.h (column P i)

theorem row_age {P : Support.Rows n p} {r : Fin p} {c : Fin n}
    (hr : P r = some c) {i : ℕ} (he : r.val + 1 + i = p) :
    i ∈ ages P ∧ column P i = c.val := by
  have hi : i < p := by omega
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hi,r,c,he,hr⟩,?_⟩
  have hre : (⟨p-1-i,by omega⟩ : Fin p) = r := Fin.ext (by dsimp; omega)
  simp [column,hi,hre,hr]

theorem age_row {P : Support.Rows n p} {i : ℕ} (hi : i ∈ ages P) :
    ∃ r : Fin p, ∃ c : Fin n, r.val + 1 + i = p ∧ P r = some c ∧ column P i = c.val := by
  obtain ⟨r,c,he,hr⟩ := (mem_filter.mp hi).2
  exact ⟨r,c,he,hr,(row_age hr he).2⟩

theorem hits_at {P : Support.Rows n p} {r : Fin p} {c : Fin n}
    (hr : P r = some c) : Support.hits top P r.val =
      Support.through (Support.physical n top r.val) c.val := by
  simp [Support.hits, r.isLt, hr]

theorem witness_lines {P : Support.Rows n p} {i : ℕ} (hi : i ∈ ages P) (top : Bool) :
    ∃ r : ℕ, r+1+i = p ∧
      (∃ d ∈ Support.hits top P r, d.1 = top ∧
        Support.index n top p d = (diagL (column P) i : ℤ)) ∧
      (∃ d ∈ Support.hits top P r, d.1 ≠ top ∧
        Support.index n top p d = (diagR n (column P) i : ℤ)) := by
  obtain ⟨r,c,he,hr,hc⟩ := age_row hi
  refine ⟨r.val,he,?_⟩
  rw [hits_at hr]
  unfold Support.through
  cases top
  · refine ⟨⟨(_, _), mem_insert_of_mem (mem_singleton_self _), rfl, ?_⟩,
      ⟨(_, _), mem_insert_self _ _, by simp, ?_⟩⟩ <;>
      simp [Support.index, Support.col, Support.physical, diagL, diagR, hc] <;> omega
  · refine ⟨⟨(_, _), mem_insert_self _ _, rfl, ?_⟩,
      ⟨(_, _), mem_insert_of_mem (mem_singleton_self _), by simp, ?_⟩⟩ <;>
      simp [Support.index, Support.col, Support.physical, diagL, diagR, hc] <;> omega

theorem clean_rows {P : Support.Rows n p} (clean : Support.Clean (Support.hits top P) p) :
    Clean n p (ages P) (column P) := by
  have uniq {i j : ℕ} {d e : Support.Diag}
      (hi : i < p) (hj : j < p) (hd : d ∈ Support.hits top P i)
      (he : e ∈ Support.hits top P j)
      (eq : Support.localLabel n top p d = Support.localLabel n top p e) : i = j := by
    have := Support.localLabel_injective n top p eq
    subst e
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (disjoint_left.mp (clean i j h hj) hd he)
    · exact h
    · exact False.elim (disjoint_left.mp (clean j i h hi) he hd)
  refine ⟨filter_subset _ _, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨r,c,_,_,hc⟩ := age_row hi
    exact hc.symm ▸ c.isLt
  · intro i hi j hj h
    obtain ⟨u,hu,⟨d,hd,hs,hidx⟩,_⟩ := witness_lines hi top
    obtain ⟨v,hv,⟨e,he,hs',hidx'⟩,_⟩ := witness_lines hj top
    have huv := uniq (by omega) (by omega) hd he
      (by simp [Support.localLabel,hs,hs',hidx,hidx',h])
    omega
  · intro i hi j hj h
    obtain ⟨u,hu,_,⟨d,hd,hs,hidx⟩⟩ := witness_lines hi top
    obtain ⟨v,hv,_,⟨e,he,hs',hidx'⟩⟩ := witness_lines hj top
    have huv := uniq (by omega) (by omega) hd he
      (by simp [Support.localLabel,hs,hs',hidx,hidx',h])
    omega

theorem touched_index {P : Support.Rows n p} {d : Support.Diag}
    (hd : d ∈ Support.touched (Support.hits top P) p) :
    ∃ i ∈ ages P, (d.1 = top →
      Support.index n top p d = (diagL (column P) i : ℤ)) ∧
      (d.1 ≠ top → Support.index n top p d = (diagR n (column P) i : ℤ)) := by
  obtain ⟨r,hr,hit⟩ := Support.mem_touched.mp hd
  rw [Support.hits, dif_pos hr] at hit
  cases he : P ⟨r,hr⟩ with
  | none => simp [he] at hit
  | some c =>
    rw [he] at hit
    have eq := Support.mem_through.mp hit
    obtain ⟨hi,hc⟩ := row_age he (i := p-1-r) (by dsimp; omega)
    refine ⟨p-1-r,hi,?_⟩
    rcases d with ⟨s,t⟩
    cases top <;> cases s <;>
      simp [Support.index,Support.col,Support.physical,diagL,diagR,hc] at eq ⊢ <;> omega

theorem touch_sub {P : Support.Rows n p} {M : Support.Mask}
    (ht : M ⊆ Support.touched (Support.hits top P) p) (t : ℝ) :
    (toKey n top p M t).L ⊆ (ages P).image (diagL (column P)) ∧
    (toKey n top p M t).R ⊆ (ages P).image (diagR n (column P)) := by
  constructor
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hs⟩ := mem_filter.mp hd
    obtain ⟨i,hi,hl,_⟩ := touched_index (ht hm)
    exact mem_image.mpr ⟨i, hi, by simp [hl hs]⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hs⟩ := mem_filter.mp hd
    obtain ⟨i,hi,_,hr⟩ := touched_index (ht hm)
    exact mem_image.mpr ⟨i, hi, by simp [hr hs]⟩

theorem coefficient_support {W : Costs} {F : Finset (Support.Rows n p)}
    {M : Support.Mask} {t : ℝ} (same : ∀ P ∈ F, cost W P = t)
    (nz : Support.coefficient top F M ≠ 0) : Supported n p W (toKey n top p M t) := by
  obtain ⟨P,hP,hclean,_,ht⟩ := Support.coefficient_ne_zero nz
  have h := touch_sub ht t
  exact ⟨ages P, column P, clean_rows hclean, h.1, h.2, (same P hP).symm⟩

def used (P : Support.Rows n p) := (Support.columns P).image Fin.val

theorem used_board (P : Support.Rows n p) : used P ⊆ range n := by
  intro i hi
  obtain ⟨c,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr c.isLt

theorem used_eq (P : Support.Rows n p) : used P = (ages P).image (column P) := by
  ext i
  constructor
  · intro hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨r,hr⟩ := Support.mem_columns.mp hc
    obtain ⟨ha,he⟩ := row_age hr (i := p-1-r.val) (by omega)
    exact mem_image.mpr ⟨_,ha,he⟩
  · intro hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨r,c,_,hr,hc⟩ := age_row ht
    exact mem_image.mpr ⟨c,Support.mem_columns.mpr ⟨r,hr⟩,hc.symm⟩

theorem col_inj {P : Support.Rows n p} (h : Support.Rooks P) :
    Set.InjOn (column P) ↑(ages P) := by
  intro i hi j hj he
  obtain ⟨r,c,hr,hc,hci⟩ := age_row hi
  obtain ⟨r',c',hr',hc',hcj⟩ := age_row hj
  have cc : c = c' := Fin.ext (by omega)
  subst c'
  have := h r r' c hc hc'
  subst r'
  omega

theorem cost_eq {P : Support.Rows n p} (W : Costs) (h : Support.Rooks P) :
    cost W P = ∑ i ∈ used P, W.h i := by
  rw [used_eq,sum_image (col_inj h)]
  rfl

theorem coefficient_explicit {W : Costs} {F : Finset (Support.Rows n p)}
    {C : Finset (Fin n)} {M : Support.Mask}
    (fiber : ∀ P ∈ F, Support.Rooks P ∧ Support.columns P = C)
    (nz : Support.coefficient top F M ≠ 0) :
    Supported n p W (toKey n top p M (∑ i ∈ C.image Fin.val, W.h i)) := by
  refine coefficient_support ?_ nz
  intro P hP
  rw [cost_eq W (fiber P hP).1, used, (fiber P hP).2]

variable {b : ℕ}

theorem mirror_index {d : Support.Diag} (hn : p+b=n)
    (hp : d ∈ Support.live n top p) (hb : d ∈ Support.live n (!top) b) :
    0 < (Support.index n top p d).toNat ∧ (Support.index n top p d).toNat < n ∧
    (Support.index n (!top) b d).toNat = n - (Support.index n top p d).toNat := by
  rcases d with ⟨s,t⟩
  cases top <;> cases s <;>
    simp [Support.live,Support.mem_line,Support.index,Support.col,Support.physical] at hp hb ⊢ <;>
    omega

theorem mirror_masks {M : Support.Mask} (hn : p+b=n) (t t' : ℝ)
    (hp : M ⊆ Support.live n top p) (hb : M ⊆ Support.live n (!top) b) :
    (toKey n top p M t).valid n ∧
    (toKey n top p M t).L.image (fun i => n-i) ⊆ (toKey n (!top) b M t').R ∧
    (toKey n top p M t).R.image (fun i => n-i) ⊆ (toKey n (!top) b M t').L := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    have hm := (mem_filter.mp hd).1
    have h := mirror_index hn (hp hm) (hb hm)
    exact ⟨h.1,h.2.1⟩
  · intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    have hm := (mem_filter.mp hd).1
    have h := mirror_index hn (hp hm) (hb hm)
    exact ⟨h.1,h.2.1⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hs⟩ := mem_filter.mp hd
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hm,by simp [hs]⟩,
      (mirror_index hn (hp hm) (hb hm)).2.2⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hs⟩ := mem_filter.mp hd
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hm,by cases top <;> simp_all⟩,
      (mirror_index hn (hp hm) (hb hm)).2.2⟩

theorem domain_from_opposite {W : Costs} {a : ℕ → ℝ} {M : Support.Mask}
    {C : Finset (Fin n)} {Q : Support.Rows n b}
    (hn : p+b=n) (ok : PieceBound n W a) (hh : ∀ i < n, 0 ≤ W.h i)
    (live : M ⊆ Support.live n top p) (rook : Support.Rooks Q)
    (disj : Disjoint C (Support.columns Q))
    (other : Support.Supported (Support.live n (!top)) (Support.hits (!top) Q) b M) :
    Domain n p p W (diagBudget n a) (C.image Fin.val)
      (toKey n top p M (∑ i ∈ C.image Fin.val, W.h i)) := by
  obtain ⟨valid,hl,hr⟩ := mirror_masks hn (∑ i ∈ C.image Fin.val, W.h i) (cost W Q)
    live other.2.1
  obtain ⟨hl',hr'⟩ := touch_sub other.2.2 (cost W Q)
  have hc : C.image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨c,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr c.isLt
  have cl : Clean n (n-p) (ages Q) (column Q) := by
    rw [show n-p=b by omega]
    exact clean_rows other.1
  refine domain_center (by omega) ok hh valid hc rfl cl (col_inj rook) ?_
    (Subset.trans hl hr') (Subset.trans hr hl')
  intro i hi hmem
  obtain ⟨r,c,_,hcol,he⟩ := age_row hi
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hmem
  have heq : u = c := Fin.ext (hu'.trans he)
  subst u
  exact disjoint_left.mp disj hu (Support.mem_columns.mpr ⟨r,hcol⟩)

theorem domain_nonzero {W : Costs} {a : ℕ → ℝ} {M : Support.Mask}
    {C : Finset (Fin n)} {F : Finset (Support.Rows n p)} {G : Finset (Support.Rows n b)}
    (hn : p+b=n) (ok : PieceBound n W a) (hh : ∀ i < n, 0 ≤ W.h i)
    (fiber : ∀ Q ∈ G, Support.Rooks Q ∧ Disjoint C (Support.columns Q))
    (nz : Support.coefficient top F M ≠ 0)
    (nz' : Support.coefficient (!top) G M ≠ 0) :
    Domain n p p W (diagBudget n a) (C.image Fin.val)
      (toKey n top p M (∑ i ∈ C.image Fin.val, W.h i)) := by
  obtain ⟨_,_,_,live,_⟩ := Support.coefficient_ne_zero nz
  obtain ⟨Q,hQ,hclean,hb,ht⟩ := Support.coefficient_ne_zero nz'
  exact domain_from_opposite hn ok hh live (fiber Q hQ).1 (fiber Q hQ).2 ⟨hclean,hb,ht⟩

theorem toKey_valid_prefix {A : ℕ} {P : Support.Rows n A} {M : Support.Mask} (t : ℝ)
    (live : M ⊆ Support.live n top p)
    (touch : M ⊆ Support.touched (Support.hits top P) p) :
    (toKey n top p M t).valid n := by
  have bounds (d : Support.Diag) (hd : d ∈ M) :
      0 < (Support.index n top p d).toNat ∧ (Support.index n top p d).toNat < n := by
    obtain ⟨i,hi,hh⟩ := Support.mem_touched.mp (touch hd)
    have hu := Support.mem_line.mp (live hd)
    have hv := Support.mem_line.mp (Support.hits_live top P i hh)
    rcases d with ⟨s,v⟩
    cases top <;> cases s <;>
      simp [Support.index,Support.col,Support.physical] at hu hv ⊢ <;> omega
  constructor <;> intro i hi <;>
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi <;>
    exact bounds d (mem_filter.mp hd).1

theorem toKey_valid {P : Support.Rows n p} {M : Support.Mask} (t : ℝ)
    (live : M ⊆ Support.live n top p)
    (touch : M ⊆ Support.touched (Support.hits top P) p) :
    (toKey n top p M t).valid n :=
  toKey_valid_prefix t live touch

theorem row_support {W : Costs} {P : Support.Rows n p} {M : Support.Mask}
    (hs : Support.Supported (Support.live n top) (Support.hits top P) p M) :
    Supported n p W (toKey n top p M (cost W P)) := by
  have h := touch_sub hs.2.2 (cost W P)
  exact ⟨ages P, column P, clean_rows hs.1, h.1, h.2, rfl⟩

theorem domain_pair {W : Costs} {a : ℕ → ℝ} {M : Support.Mask}
    {P : Support.Rows n p} {Q : Support.Rows n b}
    (hn : p+b=n) (ok : PieceBound n W a) (hh : ∀ i < n, 0 ≤ W.h i)
    (rp : Support.Rooks P) (rq : Support.Rooks Q)
    (disj : Disjoint (Support.columns P) (Support.columns Q))
    (sp : Support.Supported (Support.live n top) (Support.hits top P) p M)
    (sq : Support.Supported (Support.live n (!top)) (Support.hits (!top) Q) b M) :
    Domain n p p W (diagBudget n a) ((Support.columns P).image Fin.val)
      (toKey n top p M (cost W P)) := by
  rw [cost_eq W rp]
  exact domain_from_opposite hn ok hh sp.2.1 rq disj sq

variable {A : ℕ}

def pref (P : Support.Rows n A) (p : ℕ) : Support.Rows n p :=
  fun i => if h : i.val < A then P ⟨i.val,h⟩ else none

theorem pref_self (P : Support.Rows n A) : pref P A = P := by
  funext i
  simp [pref,i.isLt]

theorem pref_rooks {P : Support.Rows n A} (rp : Support.Rooks P) (p : ℕ) :
    Support.Rooks (pref P p) := by
  intro i j c hi hj
  unfold pref at hi hj
  split at hi
  · split at hj
    · exact Fin.ext (congrArg (@Fin.val A) (rp _ _ _ hi hj))
    · contradiction
  · contradiction

theorem used_pref {P : Support.Rows n A} {i : ℕ} : i ∈ used (pref P p) ↔
    ∃ r : Fin A, r.val < p ∧ ∃ c : Fin n, P r = some c ∧ c.val = i := by
  constructor
  · intro hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨r,hr⟩ := Support.mem_columns.mp hc
    unfold pref at hr
    split at hr
    · rename_i h
      exact ⟨⟨r.val,h⟩,r.isLt,c,hr,rfl⟩
    · contradiction
  · rintro ⟨r,hr,c,hc,rfl⟩
    exact mem_image.mpr ⟨c,Support.mem_columns.mpr
      ⟨⟨r.val,hr⟩,by simp [pref,r.isLt,hc]⟩,rfl⟩

theorem used_succ {P : Support.Rows n A} (hp : p < A) {i : ℕ} :
    i ∈ used (pref P (p+1)) ↔ i ∈ used (pref P p) ∨
      ∃ c : Fin n, P ⟨p,hp⟩ = some c ∧ c.val = i := by
  rw [used_pref,used_pref]
  constructor
  · rintro ⟨r,hr,c,hc,he⟩
    by_cases h : r.val = p
    · have h' : r = ⟨p,hp⟩ := Fin.ext h
      exact Or.inr ⟨c,h' ▸ hc,he⟩
    · exact Or.inl ⟨r,by omega,c,hc,he⟩
  · rintro (⟨r,hr,h⟩ | h)
    · exact ⟨r,by omega,h⟩
    · exact ⟨⟨p,hp⟩,Nat.lt_succ_self p,h⟩

theorem used_none {P : Support.Rows n A} (hp : p < A) (h : P ⟨p,hp⟩ = none) :
    used (pref P (p+1)) = used (pref P p) := by
  ext i
  simp [used_succ hp,h]

theorem used_some {P : Support.Rows n A} (hp : p < A) {c : Fin n}
    (h : P ⟨p,hp⟩ = some c) :
    used (pref P (p+1)) = insert c.val (used (pref P p)) := by
  ext i
  simp [used_succ hp,h,or_comm,eq_comm]

theorem fresh {P : Support.Rows n A} (rp : Support.Rooks P) (hp : p < A) {c : Fin n}
    (h : P ⟨p,hp⟩ = some c) : c.val ∉ used (pref P p) := by
  intro hm
  obtain ⟨r,hr,d,hd,he⟩ := used_pref.mp hm
  have heq : d = c := Fin.ext he
  subst d
  have hx := congrArg Fin.val (rp _ _ _ hd h)
  dsimp only at hx
  omega

theorem pref_hits {P : Support.Rows n A} (top : Bool) (hp : p ≤ A) {i : ℕ} (hi : i < p) :
    Support.hits top (pref P p) i = Support.hits top P i := by
  have hi' : i < A := lt_of_lt_of_le hi hp
  simp [Support.hits,hi,hi',pref]

theorem pref_support {P : Support.Rows n A} {M : Support.Mask}
    (hp : p ≤ A)
    (hs : Support.Supported (Support.live n top) (Support.hits top P) p M) :
    Support.Supported (Support.live n top) (Support.hits top (pref P p)) p M := by
  refine ⟨?_,hs.2.1,?_⟩
  · intro i j hi hj
    rw [pref_hits top hp (lt_trans hi hj),pref_hits top hp hj]
    exact hs.1 i j hi hj
  · intro d hd
    obtain ⟨i,hi,hh⟩ := Support.mem_touched.mp (hs.2.2 hd)
    exact Support.mem_touched.mpr ⟨i,hi,by rw [pref_hits top hp hi]; exact hh⟩

theorem pays {W : Costs} {a : ℕ → ℝ} {M : Support.Mask} {P : Support.Rows n A}
    (hn : A ≤ n) (ok : PieceBound n W a) (rp : Support.Rooks P) (hp : p ≤ A)
    (hs : Support.Supported (Support.live n top) (Support.hits top P) p M) :
    DP622.Heritage.P p W (diagBudget n a)
      (toKey n top p M (∑ i ∈ used (pref P p), W.h i)) := by
  rw [← cost_eq W (pref_rooks rp p)]
  exact supported_P (hp.trans hn) ok (row_support (pref_support hp hs))

end

end DP622.Heritage

/-! ## Recursive feasibility for one slope -/

namespace DP622.Calendar
open Finset DP622.Heritage

def feasible (n : ℕ) : ℕ → Finset ℕ → Finset ℕ → Prop
  | 0, _, B => B = ∅
  | d+1, C, B => feasible n d C (advance B) ∨ ∃ i ∈ B, i < n ∧ i ∉ C ∧
        feasible n d (insert i C) (advance (B.erase i))

private theorem shift {n p : ℕ} {C B : Finset ℕ} (f : ℕ → ℕ)
    (bounds : ∀ i ∈ B, 0 < f i ∧ f i < n-p ∧ i + f i < n ∧ i + f i ∉ C)
    (times : Set.InjOn f ↑B) (cols : Set.InjOn (fun i => i + f i) ↑B) :
    Fits n (p+1) C (advance B) := by
  let g (j : ℕ) := f (j-1)-1
  have eq (i : ℕ) : g i.succ = f i - 1 := by simp [g]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hp, ht, hc, h⟩ := bounds i hi
    rw [eq, show i.succ + (f i-1) = i+f i by omega]
    exact ⟨by omega,hc,h⟩
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := (bounds i hi).1
    have := (bounds j hj).1
    rw [eq,eq] at he
    exact congrArg Nat.succ (times hi hj (by omega))
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := (bounds i hi).1
    have := (bounds j hj).1
    dsimp only at he
    rw [eq,eq] at he
    exact congrArg Nat.succ (cols hi hj (by dsimp only; omega))

private theorem step {n p : ℕ} (hp : p < n) (C B : Finset ℕ) :
    Fits n p C B ↔ Fits n (p+1) C (advance B) ∨ ∃ i ∈ B, i < n ∧ i ∉ C ∧
        Fits n (p+1) (insert i C) (advance (B.erase i)) := by
  constructor
  · rintro ⟨f, bound, times, cols⟩
    by_cases h : ∃ i ∈ B, f i = 0
    · obtain ⟨i,hi,hf⟩ := h
      obtain ⟨_,hc,hu⟩ := bound i hi
      rw [hf, Nat.add_zero] at hc hu
      refine .inr ⟨i,hi,hc,hu,shift f ?_ (times.mono (erase_subset i B))
        (cols.mono (erase_subset i B))⟩
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have nz : f j ≠ 0 := fun h0 => hne (times hj' hi (h0.trans hf.symm))
      obtain ⟨ht,hc',hfree⟩ := bound j hj'
      refine ⟨Nat.pos_of_ne_zero nz, ht,hc',?_⟩
      rw [mem_insert, not_or]
      exact ⟨fun e => hne (cols hj' hi (by simp only [hf,Nat.add_zero]; exact e)),hfree⟩
    · left
      apply shift f _ times cols
      intro i hi
      exact ⟨Nat.pos_of_ne_zero (fun e => h ⟨i,hi,e⟩),bound i hi⟩
  · rintro (h|⟨i,_,hc,hu,h⟩)
    · exact fits_advance (Subset.refl _) h
    · exact fits_renew (b := false) hp hc hu h

theorem correct (n p : ℕ) (C B : Finset ℕ) :
    feasible n (n-p) C B ↔ Fits n p C B := by
  generalize he : n-p = d
  induction d generalizing p C B with
  | zero =>
    rw [feasible]
    constructor
    · rintro rfl
      exact ⟨id, by simp, by simp, by simp⟩
    · rintro ⟨f,bound,_⟩
      apply eq_empty_of_forall_notMem
      intro i hi
      have := (bound i hi).1
      omega
  | succ d ih =>
    have hp : p < n := by omega
    rw [feasible,step hp]
    simp only [ih (p+1) _ _ (by omega)]

end DP622.Calendar

/-! ## From row assignments to unordered sets of cells -/

namespace DP622.Cells

open Finset
open scoped Classical

abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

def good (U : ℤ → Fin n → Prop) (S : Finset (Cell n)) : Prop :=
  (∀ p ∈ S, U p.1.val p.2) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    ((p.1.val : ℤ) - q.1.val).natAbs ≠ ((p.2.val : ℤ) - q.2.val).natAbs

noncomputable def placements (U : ℤ → Fin n → Prop) (k : ℕ) :
    Finset (Finset (Cell n)) :=
  (powersetCard k (univ ×ˢ univ)).filter (good U)

theorem mem_placements {U : ℤ → Fin n → Prop} {k : ℕ} {S : Finset (Cell n)} :
    S ∈ placements U k ↔ S.card = k ∧ good U S := by
  simp [placements, subset_iff]

theorem diagonal_iff (i j c d : ℤ) :
    (i - j).natAbs ≠ (c - d).natAbs ↔ c - i ≠ d - j ∧ c + i ≠ d + j := by
  simp only [Ne, Int.natAbs_eq_natAbs_iff]
  omega

def graph (P : Support.Rows n n) : Finset (Cell n) :=
  (univ ×ˢ univ).filter fun p => P p.1 = some p.2

@[simp] theorem mem_graph {P : Support.Rows n n} {i c : Fin n} :
    (i,c) ∈ graph P ↔ P i = some c := by simp [graph]

theorem graph_injective : Function.Injective (graph (n := n)) := by
  intro P Q h
  funext i
  apply Option.ext
  intro c
  rw [← mem_graph, ← mem_graph, h]

theorem card_graph (P : Support.Rows n n) : (graph P).card = Support.degree P := by
  unfold Support.degree
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨i,c⟩ h
    exact mem_filter.mpr ⟨mem_univ _, Option.isSome_iff_exists.mpr ⟨c, mem_graph.mp h⟩⟩
  · rintro ⟨i,c⟩ hi ⟨j,d⟩ hj (h : i = j)
    subst j
    exact Prod.ext rfl (Option.some.inj ((mem_graph.mp hi).symm.trans (mem_graph.mp hj)))
  · intro i hi
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
    exact ⟨(i,c), mem_graph.mpr hc, rfl⟩

theorem good_graph (U : ℤ → Fin n → Prop) (P : Support.Rows n n) :
    good U (graph P) ↔ Support.Allowed U true P ∧ Support.Nonattacking P := by
  constructor
  · rintro ⟨hu,ha⟩
    constructor
    · intro i c hic
      exact hu (i,c) (mem_graph.mpr hic)
    · intro i j c d hij hic hjd
      have h := ha (i,c) (mem_graph.mpr hic) (j,d) (mem_graph.mpr hjd)
        (fun e => hij (congrArg Prod.fst e))
      exact ⟨h.2.1, (diagonal_iff _ _ _ _).mp h.2.2⟩
  · rintro ⟨hu,ha⟩
    constructor
    · rintro ⟨i,c⟩ hic
      exact hu i c (mem_graph.mp hic)
    · rintro ⟨i,c⟩ hic ⟨j,d⟩ hjd hne
      rw [mem_graph] at hic hjd
      have hij : i ≠ j := by
        rintro rfl
        exact hne (Prod.ext rfl (Option.some.inj (hic.symm.trans hjd)))
      have h := ha i j c d hij hic hjd
      exact ⟨hij, h.1, (diagonal_iff _ _ _ _).mpr h.2⟩

theorem exists_graph {U : ℤ → Fin n → Prop} {S : Finset (Cell n)} (h : good U S) :
    ∃ P : Support.Rows n n, graph P = S := by
  let P : Support.Rows n n := fun i =>
    if hi : ∃ c, (i,c) ∈ S then some (Classical.choose hi) else none
  refine ⟨P, ?_⟩
  ext ⟨i,c⟩
  rw [mem_graph]
  dsimp [P]
  split
  · rename_i hi
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact Classical.choose_spec hi
    · intro hc
      have he : (i,Classical.choose hi) = (i,c) := by
        by_contra hn
        exact (h.2 _ (Classical.choose_spec hi) _ hc hn).1 rfl
      exact congrArg some (congrArg Prod.snd he)
  · rename_i hi
    simp [show (i,c) ∉ S from fun hc => hi ⟨c,hc⟩]

theorem graph_mem {U : ℤ → Fin n → Prop} {k : ℕ} {P : Support.Rows n n} :
    graph P ∈ placements U k ↔ P ∈ Support.solutions U k := by
  simp only [mem_placements, card_graph, good_graph, Support.solutions,
    mem_filter, mem_univ, true_and]
  rw [and_comm, and_assoc]

theorem solutions_card (U : ℤ → Fin n → Prop) (k : ℕ) :
    (Support.solutions U k).card = (placements U k).card := by
  refine card_bij (fun P _ => graph P) (fun _ hp => graph_mem.mpr hp)
    (fun _ _ _ _ he => graph_injective he) ?_
  intro S hs
  obtain ⟨P,hP⟩ := exists_graph (mem_placements.mp hs).2
  exact ⟨P, graph_mem.mp (hP.symm ▸ hs), hP⟩

theorem placements_zero (U : ℤ → Fin n → Prop) : placements U 0 = {∅} := by
  ext S
  simp only [mem_placements, card_eq_zero, mem_singleton]
  exact ⟨And.left, fun he => ⟨he, by simp [he, good]⟩⟩

theorem placements_gt {k : ℕ} (U : ℤ → Fin n → Prop) (hk : n < k) :
    placements U k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨hc, hg⟩ := mem_placements.mp hs
  obtain ⟨P, rfl⟩ := exists_graph hg
  rw [card_graph] at hc
  have hle : Support.degree P ≤ n := by
    simpa [Support.degree] using card_filter_le (univ : Finset (Fin n)) (fun i => (P i).isSome)
  exact (Nat.not_le_of_lt hk) (hc ▸ hle)

example : ¬good (n := 3) (fun i c => i ≠ 1 ∨ c.val ≠ 1) {(0,0),(2,2)} := by
  intro h
  exact (h.2 (0,0) (by simp) (2,2) (by simp) (by decide)).2.2 (by decide)

example : good (n := 3) (fun i c => i ≠ 1 ∨ c.val ≠ 1) {(0,0),(2,1)} := by
  simp [good]

end DP622.Cells

/-! ## Change of oriented indices when one row is processed -/

namespace DP622.Movement
open Finset Support Heritage
open scoped Classical
noncomputable section
variable {n A p : ℕ} {top : Bool} {M I J : Mask}

def dir (top l : Bool) (d : Diag) : Prop := if l then d.1 = top else d.1 ≠ top

def side (n : ℕ) (top : Bool) (p : ℕ) (l : Bool) (M : Mask) :=
  (M.filter (dir top l)).image fun d => (index n top p d).toNat

theorem mem_side {x : ℕ} {l : Bool} :
    x ∈ side n top p l M ↔ ∃ d ∈ M, dir top l d ∧ (index n top p d).toNat = x := by
  simp [side, and_assoc]

theorem grow {d : Diag} (h : d ∈ live n top p) :
    (index n top (p+1) d).toNat = (index n top p d).toNat + 1 := by
  obtain ⟨s,t⟩ := d
  rw [live,mem_line] at h
  cases top <;> cases s <;> simp [index,physical,col] at * <;> omega

theorem on_row {d : Diag} {l : Bool} (hd : dir top l d)
    (h : d ∈ live n top p) (c : Fin n) :
    d ∈ through (physical n top p) c.val ↔
      (index n top p d).toNat = if l then c.val else n-1-c.val := by
  obtain ⟨s,t⟩ := d
  rw [live,mem_line] at h
  rw [mem_through]
  cases l <;> cases top <;> cases s <;> simp [dir,index,physical,col] at * <;> omega

theorem slide (l : Bool) (h : M ⊆ live n top p) :
    side n top (p+1) l M = advance (side n top p l M) := by
  ext x
  rw [mem_side,advance,mem_image]
  constructor
  · rintro ⟨d,hd,hl,rfl⟩
    exact ⟨_, mem_side.mpr ⟨d,hd,hl,rfl⟩,(grow (h hd)).symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨d,hd,hl,rfl⟩ := mem_side.mp hi
    exact ⟨d,hd,hl,grow (h hd)⟩

theorem update (l : Bool) (c : Fin n)
    (hj : J ⊆ through (physical n top p) c.val)
    (hi : prior (through (physical n top p) c.val) M J ⊆ live n top p) :
    ∃ b, side n top (p+1) l M =
      renew (side n top p l (prior (through (physical n top p) c.val) M J))
        (if l then c.val else n-1-c.val) b := by
  let X := through (physical n top p) c.val
  let u := if l then c.val else n-1-c.val
  let I := prior X M J
  have hx : X ⊆ live n top p := by
    intro d hd
    rw [live,mem_line,(mem_through.mp hd)]
    omega
  have hs : side n top (p+1) l (M \ X) = advance ((side n top p l I).erase u) := by
    have split : M \ X ⊆ I := subset_union_left
    rw [slide l (Subset.trans split hi)]
    congr 1
    ext x
    rw [mem_side,mem_erase,mem_side]
    constructor
    · rintro ⟨d,hd,hl,rfl⟩
      exact ⟨fun he => (mem_sdiff.mp hd).2 ((on_row hl (hi (split hd)) c).mpr he),
        d,split hd,hl,rfl⟩
    · rintro ⟨hne,d,hd,hl,rfl⟩
      have hnx : d ∉ X := fun e => hne ((on_row hl (hi hd) c).mp e)
      refine ⟨d,?_,hl,rfl⟩
      exact (mem_union.mp hd).resolve_right (fun e => hnx (hj e))
  have mem (d : Diag) (hd : d ∈ X) (hl : dir top l d) :
      (index n top (p+1) d).toNat = u+1 := by
    rw [grow (hx hd), (on_row hl (hx hd) c).mp hd]
  change ∃ b, side n top (p+1) l M = renew (side n top p l I) u b
  by_cases h : ∃ d ∈ M, d ∈ X ∧ dir top l d
  · refine ⟨true,?_⟩
    simp only [renew, if_true, ← hs]
    ext x
    rw [mem_insert,mem_side,mem_side]
    constructor
    · rintro ⟨d,hd,hl,rfl⟩
      by_cases hdx : d ∈ X
      · exact .inl (mem d hdx hl)
      · exact .inr ⟨d,mem_sdiff.mpr ⟨hd,hdx⟩,hl,rfl⟩
    · rintro (rfl|⟨d,hd,hl,e⟩)
      · obtain ⟨d,hd,hx',hl⟩ := h
        exact ⟨d,hd,hl,mem d hx' hl⟩
      · exact ⟨d,(mem_sdiff.mp hd).1,hl,e⟩
  · refine ⟨false,?_⟩
    simp only [renew, Bool.false_eq_true, if_false, ← hs]
    ext x
    rw [mem_side,mem_side]
    constructor
    · rintro ⟨d,hd,hl,rfl⟩
      exact ⟨d,mem_sdiff.mpr ⟨hd,fun e => h ⟨d,hd,e,hl⟩⟩,hl,rfl⟩
    · rintro ⟨d,hd,hl,rfl⟩
      exact ⟨d,(mem_sdiff.mp hd).1,hl,rfl⟩

def cell (n : ℕ) (top : Bool) (p : ℕ) (c : Fin n) (l : Bool) : Diag :=
  let s := if l then top else !top
  let r := physical n top p
  (s, if s then (c.val : ℤ) - r else c.val + r)

theorem cell_inc (c : Fin n) (l : Bool) (d : Diag) :
    d ∈ through (physical n top p) c.val ∧ dir top l d ↔ d = cell n top p c l := by
  obtain ⟨s,t⟩ := d
  cases top <;> cases l <;> cases s <;> simp [through,dir,cell]

theorem closed (l : Bool) (c : Fin n)
    (hj : J ⊆ through (physical n top p) c.val)
    (hi : prior (through (physical n top p) c.val) M J ⊆ live n top p) :
    (if l then c.val else n-1-c.val) ∈
      side n top p l (prior (through (physical n top p) c.val) M J) ↔
      cell n top p c l ∈ J := by
  rw [mem_side]
  constructor
  · rintro ⟨d,hd,hl,he⟩
    have e := (on_row hl (hi hd) c).mpr he
    rw [← (cell_inc c l d).mp ⟨e,hl⟩]
    exact (mem_union.mp hd).resolve_left (fun h => (mem_sdiff.mp h).2 e)
  · intro hm
    have hl := ((cell_inc (p:=p) (top:=top) c l _).mpr rfl).2
    have hd := mem_union_right (M \ through (physical n top p) c.val) hm
    exact ⟨_,hd,hl,(on_row hl (hi hd) c).mp (hj hm)⟩

theorem signs (c : Fin n)
    (hj : J ⊆ through (physical n top p) c.val)
    (hi : prior (through (physical n top p) c.val) M J ⊆ live n top p) :
    Support.sign J =
    Heritage.sign (side n top p true (prior (through (physical n top p) c.val) M J)) c.val *
    Heritage.sign (side n top p false (prior (through (physical n top p) c.val) M J)) (n-1-c.val) := by
  let x := cell n top p c true
  let y := cell n top p c false
  have hx : c.val ∈ side n top p true (prior (through (physical n top p) c.val) M J) ↔ x ∈ J :=
    closed true c hj hi
  have hy : n-1-c.val ∈ side n top p false (prior (through (physical n top p) c.val) M J) ↔ y ∈ J :=
    closed false c hj hi
  have ne : x ≠ y := by cases top <;> simp [x,y,cell]
  have sub : ∀ d ∈ J, d = x ∨ d = y := by
    intro d hd
    by_cases h : d.1 = top
    · exact .inl ((cell_inc c true d).mp ⟨hj hd,by simp [dir,h]⟩)
    · exact .inr ((cell_inc c false d).mp ⟨hj hd,by simp [dir,h]⟩)
  simp only [Heritage.sign,hx,hy]
  by_cases a : x ∈ J <;> by_cases b : y ∈ J
  · have eq : J = {x,y} := by
      ext d
      simp only [mem_insert,mem_singleton]
      exact ⟨sub d,by rintro (rfl|rfl) <;> assumption⟩
    simp [Support.sign,eq,ne]
  · have eq : J = {x} := by
      ext d
      simp only [mem_singleton]
      exact ⟨fun h => (sub d h).resolve_right (fun e => b (e ▸ h)),by rintro rfl; exact a⟩
    simp [Support.sign,eq,ne.symm]
  · have eq : J = {y} := by
      ext d
      simp only [mem_singleton]
      exact ⟨fun h => (sub d h).resolve_left (fun e => a (e ▸ h)),by rintro rfl; exact b⟩
    simp [Support.sign,eq,ne]
  · have eq : J = ∅ := by
      refine eq_empty_of_forall_notMem fun d hd => ?_
      rcases sub d hd with rfl|rfl <;> contradiction
    simp [Support.sign,eq]

end
end DP622.Movement

/-! ## Real-valued weights and their inequalities -/

namespace DP622.Weights
open DP622.Heritage
noncomputable section

def α : ℝ := 1548 / 1000
def b : ℝ := 1023 / 1000
def u : ℝ := 5775 / 100000
def v : ℝ := 807 / 10000
def z : ℝ := u^2 + v^2

def w (s : ℝ) := α * max 0 ((max 0 (b-s))^2 - z)
def diag (s : ℝ) := α * max 0 (z - (s-b)^2)
def h (x : ℝ) := 2 * α * max 0 ((x-1/2)^2 - u^2)
def g (y : ℝ) := 2 * α * max 0 ((max 0 (b-1/2-y))^2 - v^2)
def e (y : ℝ) := α * (z - (b-1)^2 + 2*(b-1)*y)

def W (n : ℕ) : Costs := sample n w h g e
def a (n : ℕ) : ℕ → ℝ := fun i => diag (i / (n : ℝ))

private theorem scale : 0 ≤ α := by norm_num [α]
private theorem shift : 0 ≤ b - 1 := by norm_num [b]
private theorem gap : (b-1)^2 ≤ z := by norm_num [b,z,u,v]

theorem w_nonneg (s : ℝ) : 0 ≤ w s :=
  mul_nonneg scale (le_max_left _ _)

theorem diag_nonneg (s : ℝ) : 0 ≤ diag s :=
  mul_nonneg scale (le_max_left _ _)

theorem h_nonneg (x : ℝ) : 0 ≤ h x :=
  mul_nonneg (mul_nonneg (by norm_num) scale) (le_max_left _ _)

theorem g_nonneg (y : ℝ) : 0 ≤ g y :=
  mul_nonneg (mul_nonneg (by norm_num) scale) (le_max_left _ _)

private theorem supplement {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ z - (b-1)^2 + 2*(b-1)*y :=
  add_nonneg (sub_nonneg.mpr gap) (mul_nonneg (mul_nonneg (by norm_num) shift) hy)

theorem e_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ e y :=
  mul_nonneg scale (supplement hy)

private theorem clipped_sq {t r : ℝ} (ht : t ≤ r) : (max 0 t)^2 ≤ r^2 := by
  rcases le_total t 0 with ht₀ | ht₀
  · simpa only [max_eq_left ht₀, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg r
  · rw [max_eq_right ht₀]
    exact (sq_le_sq₀ ht₀ (ht₀.trans ht)).mpr ht

theorem w_zero {s : ℝ} (hs : 1 ≤ s) : w s = 0 := by
  have ht := (clipped_sq (sub_le_sub_left hs b)).trans gap
  rw [w, max_eq_left (sub_nonpos.mpr ht), mul_zero]

private theorem single (s : ℝ) : w s ≤ α * ((s-b)^2 - z) + diag s := by
  unfold w diag
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ scale
  apply max_le
  · linarith only [le_max_right 0 (z-(s-b)^2)]
  · linarith only [clipped_sq (le_refl (b-s)), le_max_left 0 (z-(s-b)^2)]

private theorem half {s x : ℝ} (hs : b-s ≤ x-1/2 ∨ b-s ≤ 1/2-x) :
    w s ≤ α * max 0 ((x-1/2)^2 - u^2) := by
  unfold w z
  apply mul_le_mul_of_nonneg_left _ scale
  apply max_le_max_left
  rcases hs with hs | hs <;> linarith only [sq_nonneg v, clipped_sq hs]

theorem piece_real (x y : ℝ) :
    w (x+y) + w (1-x+y) ≤ h x + g y + diag (x+y) + diag (1-x+y) := by
  rcases le_total y (b-1/2) with hy | hy
  · have pair : α * ((x+y-b)^2-z) + α * ((1-x+y-b)^2-z) ≤ h x + g y := by
      unfold h g z
      rw [max_eq_right (sub_nonneg.mpr hy)]
      linarith only
        [mul_le_mul_of_nonneg_left (le_max_right 0 ((x-1/2)^2-u^2)) scale,
         mul_le_mul_of_nonneg_left (le_max_right 0 ((b-1/2-y)^2-v^2)) scale]
    linarith only [pair, single (x+y), single (1-x+y)]
  · have hl := half (s := x+y) (x := x) (Or.inr (by linarith only [hy]))
    have hr := half (s := 1-x+y) (x := x) (Or.inl (by linarith only [hy]))
    unfold h
    linarith only [hl, hr, g_nonneg y, diag_nonneg (x+y), diag_nonneg (1-x+y)]

private theorem disjoint (s : ℝ) : w s = 0 ∨ diag s = 0 := by
  rcases le_total ((max 0 (b-s))^2) z with ht | ht
  · left
    rw [w, max_eq_left (sub_nonpos.mpr ht), mul_zero]
  · right
    have hsq : z ≤ (s-b)^2 := by
      linarith only [ht, clipped_sq (le_refl (b-s))]
    rw [diag, max_eq_left (sub_nonpos.mpr hsq), mul_zero]

private theorem diag_le_e {s y : ℝ} (hy : 0 ≤ y) (hs : s ≤ 1+y) :
    diag s ≤ e y := by
  unfold diag e
  apply mul_le_mul_of_nonneg_left _ scale
  apply max_le (supplement hy)
  linarith only [sq_nonneg (s-1), mul_le_mul_of_nonneg_left hs shift]

theorem local_real {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) :
    w (x+y) + w (1-x+y) ≤ h x + g y + e y := by
  have pair := piece_real x y
  rcases disjoint (x+y) with hl | hl
  · rcases disjoint (1-x+y) with hr | hr
    · rw [hl, hr, zero_add]
      exact add_nonneg (add_nonneg (h_nonneg x) (g_nonneg y)) (e_nonneg hy)
    · linarith only [pair, hr, diag_le_e hy (add_le_add_left hx' y)]
  · have hs : 1-x+y ≤ 1+y := by linarith only [hx]
    linarith only [pair, hl, diag_le_e hy hs]

theorem local_ok {n : ℕ} (hn : 0 < n) : LocalBound n (W n) :=
  local_of_real hn w h g e (fun s _ => w_nonneg s)
    (fun y hy _ => add_nonneg (g_nonneg y) (e_nonneg hy))
    (fun _ hx hx' _ hy _ => local_real hx hx' hy)

theorem piece_ok {n : ℕ} (hn : 0 < n) : PieceBound n (W n) (a n) :=
  piece_of_real hn w h g e diag (fun s _ => w_nonneg s)
    (fun s _ => diag_nonneg s) (fun y _ _ => g_nonneg y)
    (fun x _ _ y _ _ => piece_real x y)

theorem hh {n : ℕ} : ∀ i < n, 0 ≤ (W n).h i :=
  fun i _ => h_nonneg (((i : ℝ)+1/2)/n)

end
end DP622.Weights

/-! ## Applying the guard lemmas to the signed count -/

namespace DP622.Composed
open Finset Support Heritage Movement
open scoped Classical
noncomputable section
variable {n A p : ℕ} {top : Bool} {M I J : Mask}

theorem key (t : ℝ) :
    toKey n top p M t = ⟨side n top p true M, side n top p false M, t⟩ := by
  simp only [toKey,side,Key.mk.injEq, and_true]
  constructor <;> (ext x; simp [dir])

theorem play_edge (W : Costs) (C : Finset ℕ) (c : Fin n) (t : ℝ)
    (board : C ⊆ range n) (free : c.val ∉ C)
    (hj : J ⊆ through (physical n top p) c.val)
    (hi : prior (through (physical n top p) c.val) M J ⊆ live n top p)
    (old : (toKey n top p (prior (through (physical n top p) c.val) M J) t).valid n)
    (next : (toKey n top (p+1) M (t+W.h c.val)).valid n) :
    ExplicitStep n W.h C (toKey n top p (prior (through (physical n top p) c.val) M J) t)
      (insert c.val C) (toKey n top (p+1) M (t+W.h c.val)) (Support.sign J) := by
  obtain ⟨l,hl⟩ := update true c hj hi
  obtain ⟨r,hr⟩ := update false c hj hi
  rw [key] at old
  rw [key,hl,hr] at next
  rw [key,key,hl,hr,signs c hj hi]
  exact .put _ _ _ l r board free c.isLt old next

def state (W : Costs) (top : Bool) (R : Rows n A) (p : ℕ) (M : Mask) :=
  toKey n top p M (∑ i ∈ used (pref R p), W.h i)

theorem edge (W : Costs) {R : Rows n A} (rp : Rooks R) (hp : p < A)
    (hm : M ⊆ live n top (p+1)) (ht : M ⊆ touched (hits top R) (p+1))
    (hj : J ⊆ hits top R p) (hi : prior (hits top R p) M J ⊆ live n top p)
    (hu : prior (hits top R p) M J ⊆ touched (hits top R) p) :
    ExplicitStep n W.h (used (pref R p)) (state W top R p (prior (hits top R p) M J))
      (used (pref R (p+1))) (state W top R (p+1) M) (Support.sign J) := by
  have old := toKey_valid_prefix (∑ i ∈ used (pref R p), W.h i) hi hu
  have next := toKey_valid_prefix (∑ i ∈ used (pref R (p+1)), W.h i) hm ht
  unfold state
  cases h : R ⟨p,hp⟩ with
  | none =>
    have hx : hits top R p = ∅ := by simp [hits,hp,h]
    rw [hx] at hj hi old ⊢
    have e : J = ∅ := subset_empty.mp hj
    subst J
    simp only [prior,sdiff_empty,union_empty] at hi old ⊢
    rw [used_none hp h,key,slide true hi,slide false hi] at next
    rw [key] at old
    rw [used_none hp h,key,key,slide true hi,slide false hi]
    simp only [Support.sign,card_empty,pow_zero]
    exact .passRow _ _ old next
  | some c =>
    have hx : hits top R p = through (physical n top p) c.val := by simp [hits,hp,h]
    rw [hx] at hj hi old ⊢
    have hf := fresh rp hp h
    rw [used_some hp h,sum_insert hf] at next ⊢
    rw [add_comm (W.h c.val)] at next ⊢
    exact play_edge W _ c _ (used_board _) hf hj hi old next

def domain (n : ℕ) (W : Costs) (a : ℕ → ℝ) : Guard n :=
  fun {A} top R p M => Domain n A p W (diagBudget n a) (used (pref R p)) (state W top R p M)

def paid (n : ℕ) (W : Costs) (a : ℕ → ℝ) : Guard n :=
  fun top R p M => Heritage.P p W (diagBudget n a) (state W top R p M)

theorem invariance (W : Costs) (a : ℕ → ℝ) (P Q : Rows n A)
    (eq : used (pref P p) = used (pref Q p)) (h : localLabel n top p '' (M : Set Diag) =
    localLabel n top p '' (I : Set Diag)) :
    (domain n W a top P p M ↔ domain n W a top Q p I) ∧
    (paid n W a top P p M ↔ paid n W a top Q p I) := by
  have e : M = I := Finset.coe_injective ((localLabel_injective n top p).image_injective h)
  subst I
  simp only [domain,paid,state,eq,and_self,iff_self]

theorem backwards {W : Costs} {a : ℕ → ℝ} {R : Rows n A} (rp : Rooks R)
    (ha : A ≤ (n+1)/2) (ok : LocalBound n W) :
    Back (domain n W a) top R := by
  intro p hp M J hm ht hs hj hi hu
  exact domain_inherits ha hp ok (edge W rp hp hm ht hj hi hu) hs

theorem count (x y k : ℕ) (U : ℤ → Fin (x+y) → Prop)
    (W : Costs) (a : ℕ → ℝ) (hx : x ≤ (x+y+1)/2) (hy : y ≤ (x+y+1)/2)
    (hl : LocalBound (x+y) W) (hb : PieceBound (x+y) W a) (hh : ∀ i < x+y, 0 ≤ W.h i) :
    guardedExplicit (domain (x+y) W a) (paid (x+y) W a)
      (placements x U true) (placements y U false) k = ((solutions U k).card : ℤ) := by
  apply guarded_count
  · intro A h top R rp
    exact backwards rp (by omega) hl
  · intro A h top R rp p hp M hs
    exact pays (by omega) hb rp hp hs
  · intro R T rp rt hd M hr ht
    have t := domain_pair (top:=true) rfl hb hh rp rt hd hr ht
    have b := domain_pair (top:=false) (show y+x=x+y by omega) hb hh rt rp hd.symm ht hr
    rw [cost_eq W rp] at t
    rw [cost_eq W rt] at b
    simp only [domain,state,pref_self]
    exact ⟨t,b⟩

end

end DP622.Composed

/-! ## Equality with the cell count -/

namespace DP622
open Heritage Composed
noncomputable section

def result (n k : ℕ) (U : ℤ → Fin n → Prop) : ℤ :=
  Support.guardedExplicit (domain n (Weights.W n) (Weights.a n))
    (paid n (Weights.W n) (Weights.a n))
    (Support.placements (n/2) U true) (Support.placements (n-n/2) U false) k

theorem cuts {n : ℕ} (x y k : ℕ) (U : ℤ → Fin n → Prop)
    (hn : x+y = n) (hx : x ≤ (n+1)/2) (hy : y ≤ (n+1)/2) :
    Support.guardedExplicit (domain n (Weights.W n) (Weights.a n))
      (paid n (Weights.W n) (Weights.a n))
      (Support.placements x U true) (Support.placements y U false) k =
      ((Cells.placements U k).card : ℤ) := by
  have loc : LocalBound n (Weights.W n) := by
    by_cases h : 0 < n
    · exact Weights.local_ok h
    · exact ⟨fun _ => Weights.w_nonneg _, fun _ hg => by omega,fun _ hg => by omega⟩
  have piece : PieceBound n (Weights.W n) (Weights.a n) := by
    by_cases h : 0 < n
    · exact Weights.piece_ok h
    · exact ⟨fun _ => Weights.w_nonneg _,fun _ _ => Weights.g_nonneg _,
        fun _ => Weights.diag_nonneg _,fun _ hg => by omega⟩
  subst n
  rw [← Cells.solutions_card]
  exact Composed.count x y k U _ _ hx hy loc piece Weights.hh

theorem exact_count (n k : ℕ) (U : ℤ → Fin n → Prop) :
    result n k U = ((Cells.placements U k).card : ℤ) :=
  cuts (n/2) (n-n/2) k U (by omega) (by omega) (by omega)

end

end DP622

/-! ## Column tables and reflection of masks -/

namespace DP622.Join

open Finset
open scoped Classical
open DP622.Support

abbrev Col (n : ℕ) := Finset (Fin n)
abbrev Table (n : ℕ) := Col n → ℤ

variable {n : ℕ}

noncomputable def pair (k : ℕ) (F G : Table n) : ℤ :=
  ∑ C, ∑ D, if Compatible k C D then F C * G D else 0

def zeta (F : Table n) (r : ℕ) (E : Col n) : ℤ :=
  ∑ C ∈ powersetCard r E, F C

theorem pair_comm (k : ℕ) (F G : Table n) : pair k F G = pair k G F := by
  unfold pair
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
  have h : Compatible k C D ↔ Compatible k D C := by
    rw [Compatible,Compatible,disjoint_comm,Nat.add_comm]
  simp only [h,mul_comm (F C) (G D)]

theorem pair_zeta (k : ℕ) (F G : Table n) :
    pair k F G = ∑ D, if D.card ≤ k then
      zeta F (k - D.card) (univ \ D) * G D else 0 := by
  unfold pair
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro D _
  by_cases hd : D.card ≤ k
  · have hs : univ.filter (fun C => Compatible k C D) =
        powersetCard (k - D.card) (univ \ D) := by
      ext C
      rw [mem_filter]
      simp only [mem_univ,true_and,Compatible,mem_powersetCard,
        subset_sdiff,subset_univ]
      exact and_congr_right fun _ => by omega
    rw [if_pos hd,← sum_filter,hs,zeta,sum_mul]
  · rw [if_neg hd]
    refine sum_eq_zero fun C _ => if_neg ?_
    rintro ⟨_,he⟩
    omega

theorem pair_submasks (k : ℕ) (F G : Table n) :
    pair k F G = ∑ C, F C * ∑ D ∈ (univ \ C).powerset,
      if C.card + D.card = k then G D else 0 := by
  unfold pair
  refine sum_congr rfl ?_
  intro C _
  have hs : univ.filter (fun D => Compatible k C D) =
      (univ \ C).powerset.filter (fun D => C.card + D.card = k) := by
    ext D
    simp only [mem_filter,mem_univ,true_and,Compatible,mem_powerset,
      subset_sdiff,subset_univ,disjoint_comm (a := C)]
  rw [← sum_filter,← sum_filter,hs,mul_sum]

def restrict (A : Finset (Col n)) (F : Table n) : Table n :=
  fun C => if C ∈ A then F C else 0

theorem pair_restrict (k : ℕ) (A B : Finset (Col n)) (F G : Table n) :
    pair k (restrict A F) (restrict B G) =
      ∑ CD ∈ A ×ˢ B, if Compatible k CD.1 CD.2 then F CD.1 * G CD.2 else 0 := by
  rw [pair,← sum_product']
  symm
  trans ∑ CD ∈ A ×ˢ B, if Compatible k CD.1 CD.2 then
    restrict A F CD.1 * restrict B G CD.2 else 0
  · refine sum_congr rfl ?_
    intro CD h
    obtain ⟨hc,hd⟩ := mem_product.mp h
    simp [restrict,hc,hd]
  · refine sum_subset (product_subset_product (subset_univ A) (subset_univ B)) ?_
    intro CD _ h
    by_cases hc : CD.1 ∈ A
    · have hd : CD.2 ∉ B := fun h' => h (mem_product.mpr ⟨hc,h'⟩)
      simp [restrict,hd]
    · simp [restrict,hc]

theorem reorder {α : Type} (k : ℕ) (A B : Finset (Col n)) (S : Finset α)
    (w : α → ℤ) (F G : α → Table n) :
    (∑ CD ∈ A ×ˢ B, if Compatible k CD.1 CD.2 then
      ∑ M ∈ S, w M * F M CD.1 * G M CD.2 else 0) =
    ∑ M ∈ S, w M * pair k (restrict A (F M)) (restrict B (G M)) := by
  simp only [pair_restrict,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl ?_
  intro CD _
  by_cases hc : Compatible k CD.1 CD.2 <;> simp [hc,mul_assoc]

noncomputable def rowsTable {a : ℕ} (X : Finset (Rows n a))
    (K : Finset (Rows n a) → Mask → ℤ) (M : Mask) : Table n :=
  restrict (X.image columns) (fun C => K (X.filter fun P => columns P = C) M)

theorem reorder_rows {a b : ℕ} (k : ℕ) (X : Finset (Rows n a)) (Y : Finset (Rows n b))
    (K : Finset (Rows n a) → Mask → ℤ) (L : Finset (Rows n b) → Mask → ℤ) :
    (∑ CD ∈ X.image columns ×ˢ Y.image columns,
      if Compatible k CD.1 CD.2 then
        ∑ M ∈ (center n a b).powerset, sign M *
          K (X.filter fun P => columns P = CD.1) M *
          L (Y.filter fun Q => columns Q = CD.2) M else 0) =
    ∑ M ∈ (center n a b).powerset, sign M *
      pair k (rowsTable X K M) (rowsTable Y L M) :=
  reorder k (X.image columns) (Y.image columns) (center n a b).powerset sign
    (fun M C => K (X.filter fun P => columns P = C) M)
    (fun M D => L (Y.filter fun Q => columns Q = D) M)

section Reflection

variable {α β : Type} [DecidableEq α] [LinearOrder β]

theorem sum_reflected (S : Finset α) (τ : α → α) (key : α → β) (f : α → ℤ)
    (closed : ∀ M ∈ S, τ M ∈ S)
    (inv : ∀ M ∈ S, τ (τ M) = M)
    (sep : ∀ M ∈ S, key M = key (τ M) → M = τ M)
    (symm : ∀ M ∈ S, f (τ M) = f M) :
    ∑ M ∈ S, f M =
      2 * (∑ M ∈ S with key M < key (τ M), f M) +
        ∑ M ∈ S with M = τ M, f M := by
  have he : (∑ M ∈ S with key (τ M) < key M, f M) =
      ∑ M ∈ S with key M < key (τ M), f M := by
    refine sum_bij' (fun M _ => τ M) (fun M _ => τ M) ?_ ?_ ?_ ?_ ?_
    · intro M h
      obtain ⟨hm,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨closed M hm, by rw [inv M hm]; exact hl⟩
    · intro M h
      obtain ⟨hm,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨closed M hm, by rw [inv M hm]; exact hl⟩
    · exact fun M h => inv M (mem_filter.mp h).1
    · exact fun M h => inv M (mem_filter.mp h).1
    · exact fun M h => (symm M (mem_filter.mp h).1).symm
  rw [two_mul]
  conv_rhs =>
    lhs
    rhs
    rw [← he]
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro M hm
  rcases lt_trichotomy (key M) (key (τ M)) with hl | h | hg
  · have hn : M ≠ τ M := fun h => (ne_of_lt hl) (congrArg key h)
    simp [hl,not_lt.mpr hl.le,hn]
  · have hf := sep M hm h
    rw [if_pos hf]
    simp [h]
  · have hn : M ≠ τ M := fun h => (ne_of_gt hg) (congrArg key h)
    simp [hg,not_lt.mpr hg.le,hn]

theorem reflected_join (k : ℕ) (S : Finset α) (τ : α → α) (key : α → β)
    (w : α → ℤ) (F : α → Table n)
    (closed : ∀ M ∈ S, τ M ∈ S)
    (inv : ∀ M ∈ S, τ (τ M) = M)
    (sep : ∀ M ∈ S, key M = key (τ M) → M = τ M)
    (pres : ∀ M ∈ S, w (τ M) = w M) :
    (∑ M ∈ S, w M * pair k (F M) (F (τ M))) =
      2 * (∑ M ∈ S with key M < key (τ M), w M * pair k (F M) (F (τ M))) +
        ∑ M ∈ S with M = τ M, w M * pair k (F M) (F (τ M)) := by
  refine sum_reflected S τ key _ closed inv sep ?_
  intro M hm
  rw [pres M hm, inv M hm,pair_comm]

end Reflection

def mirror (n : ℕ) (d : Diag) : Diag :=
  if d.1 then (false, d.2 + n - 1) else (true, d.2 - n + 1)

def mirrorMask (n : ℕ) (M : Mask) : Mask := M.image (mirror n)

theorem mirror_inv (n : ℕ) : Function.Involutive (mirror n) := by
  rintro ⟨s,t⟩
  cases s <;> simp [mirror] <;> omega

theorem mirrorMask_inv (n : ℕ) (M : Mask) : mirrorMask n (mirrorMask n M) = M := by
  rw [mirrorMask,mirrorMask,image_image]
  exact (image_congr (fun d _ => mirror_inv n d) :
    M.image (mirror n ∘ mirror n) = M.image id).trans image_id

theorem mirrorMask_sign (n : ℕ) (M : Mask) : sign (mirrorMask n M) = sign M := by
  rw [sign,sign,mirrorMask,card_image_of_injective _ (mirror_inv n).injective]

theorem mirrorMask_center (n a : ℕ) (M : Mask) (hm : M ∈ (center n a a).powerset) :
    mirrorMask n M ∈ (center n a a).powerset := by
  refine mem_powerset.mpr ?_
  intro d hd
  obtain ⟨⟨s,t⟩,ht,rfl⟩ := mem_image.mp hd
  have h := mem_powerset.mp hm ht
  cases s <;> simp [center,live,mem_line,physical,col,mirror] at h ⊢ <;> omega

theorem mirrorMask_local {a : ℕ} (hn : a + a = n) (M : Mask) :
    (mirrorMask n M).image (localLabel n true a) =
      (M.image (localLabel n true a)).image (reflect n) := by
  rw [← (reflected_mask hn M).1,mirrorMask,image_image]
  refine image_congr ?_
  rintro ⟨s,t⟩ _
  cases s <;> simp [localLabel,index,col,physical,mirror] <;> omega

theorem mirror_hits {a : ℕ} (P : Rows n a) (i : ℕ) (d : Diag) :
    d ∈ hits false P i ↔ mirror n d ∈ hits true P i := by
  by_cases hi : i < a
  · rw [hits,hits,dif_pos hi,dif_pos hi]
    cases P ⟨i,hi⟩ with
    | none => simp
    | some c =>
      rcases d with ⟨s,t⟩
      cases s <;> simp [mem_through,physical,col,mirror] <;> omega
  · simp [hits,hi]

theorem mirror_clean {a : ℕ} (P : Rows n a) :
    Clean (hits false P) a ↔ Clean (hits true P) a := by
  constructor
  · intro h i j hij hj
    refine disjoint_left.mpr ?_
    intro d hi hd
    have he : mirror n d ∈ hits false P i := by
      rwa [mirror_hits,mirror_inv n d]
    exact disjoint_left.mp (h i j hij hj) he (by rwa [mirror_hits,mirror_inv n d])
  · intro h i j hij hj
    exact disjoint_left.mpr fun d hi hd =>
      disjoint_left.mp (h i j hij hj) ((mirror_hits P i d).mp hi) ((mirror_hits P j d).mp hd)

theorem mirror_supported {a : ℕ} (P : Rows n a) (M : Mask) :
    Supported (live n false) (hits false P) a M ↔
      Supported (live n true) (hits true P) a (mirrorMask n M) := by
  have hl : ∀ d, d ∈ live n false a ↔ mirror n d ∈ live n true a := by
    rintro ⟨s,t⟩
    cases s <;> simp [live,mem_line,col,physical,mirror] <;> omega
  have ht : ∀ d, d ∈ touched (hits false P) a ↔ mirror n d ∈ touched (hits true P) a := by
    intro d
    simp only [mem_touched,mirror_hits]
  rw [Supported,Supported,mirror_clean,mirrorMask,image_subset_iff,image_subset_iff]
  simp only [Finset.subset_iff,hl,ht]

theorem mirror_coefficient {a : ℕ} (X : Finset (Rows n a)) (M : Mask) :
    coefficient false X M = coefficient true X (mirrorMask n M) := by
  rw [coefficient_eq,coefficient_eq]
  congr 2
  exact filter_congr fun P _ => mirror_supported P M

theorem mirror_table {a : ℕ} (X : Finset (Rows n a)) (M : Mask) :
    rowsTable X (coefficient false) M =
      rowsTable X (coefficient true) (mirrorMask n M) := by
  funext C
  simp only [rowsTable,restrict,mirror_coefficient]

theorem explicit_reflected {a : ℕ} {β : Type} [LinearOrder β]
    (k : ℕ) (X : Finset (Rows n a)) (key : Mask → β)
    (sep : ∀ M ∈ (center n a a).powerset,
      key M = key (mirrorMask n M) → M = mirrorMask n M) :
    let F := rowsTable X (coefficient true)
    let T := fun M => sign M * pair k (F M) (F (mirrorMask n M))
    explicitSum X X k =
      2 * (∑ M ∈ (center n a a).powerset with key M < key (mirrorMask n M), T M) +
        ∑ M ∈ (center n a a).powerset with M = mirrorMask n M, T M := by
  dsimp only
  trans ∑ M ∈ (center n a a).powerset, sign M *
    pair k (rowsTable X (coefficient true) M) (rowsTable X (coefficient false) M)
  · exact reorder_rows k X X (coefficient true) (coefficient false)
  simp only [mirror_table]
  exact reflected_join k _ (mirrorMask n) key sign (rowsTable X (coefficient true))
    (mirrorMask_center n a) (fun M _ => mirrorMask_inv n M) sep (fun M _ => mirrorMask_sign n M)

end DP622.Join

/-! ## Joining the half tables -/

namespace DP622.Fast

open Finset Support Movement Join
open scoped Classical
noncomputable section

variable {n a p : ℕ}

def SymmetricRows (U : ℤ → Fin n → Prop) : Prop :=
  ∀ i : Fin n, ∀ c, U i.val c ↔ U ((n : ℤ) - 1 - i.val) c

theorem same_placements {U : ℤ → Fin n → Prop} (hu : SymmetricRows U) (ha : a ≤ n) :
    placements a U false = placements a U true := by
  unfold placements
  refine filter_congr ?_
  intro R _
  refine and_congr_left fun _ => ?_
  constructor
  · intro h i c hic
    exact (hu ⟨i.val,lt_of_lt_of_le i.isLt ha⟩ c).mpr (h i c hic)
  · intro h i c hic
    exact (hu ⟨i.val,lt_of_lt_of_le i.isLt ha⟩ c).mp (h i c hic)

theorem side_mirror (n p : ℕ) (l : Bool) (M : Mask) :
    side n false p l M = side n true p l (mirrorMask n M) := by
  have hd : ∀ d, dir false l d ↔ dir true l (mirror n d) := by
    rintro ⟨s,t⟩
    cases l <;> cases s <;> simp [dir,mirror]
  have hi : ∀ d, index n false p d = index n true p (mirror n d) := by
    rintro ⟨s,t⟩
    cases s <;> simp [index,mirror,col,physical] <;> omega
  ext x
  rw [mem_side,mem_side]
  constructor
  · rintro ⟨d,h,hdir,rfl⟩
    exact ⟨mirror n d,mem_image_of_mem _ h,(hd d).mp hdir,by rw [hi]⟩
  · rintro ⟨e,h,hdir,rfl⟩
    obtain ⟨d,hd',rfl⟩ := mem_image.mp h
    exact ⟨d,hd',(hd d).mpr hdir,by rw [hi]⟩

theorem state_mirror (W : Heritage.Costs) (R : Rows n a) (p : ℕ) (M : Mask) :
    Composed.state W false R p M =
      Composed.state W true R p (mirrorMask n M) := by
  rw [Composed.state,Composed.state,Composed.key,Composed.key,side_mirror,side_mirror]

abbrev dom (n : ℕ) : Guard n := Composed.domain n (Weights.W n) (Weights.a n)
abbrev budget (n : ℕ) : Guard n := Composed.paid n (Weights.W n) (Weights.a n)

theorem guards_mirror (R : Rows n a) (p : ℕ) (M : Mask) :
    (dom n false R p M ↔ dom n true R p (mirrorMask n M)) ∧
    (budget n false R p M ↔ budget n true R p (mirrorMask n M)) := by
  simp only [dom,budget,Composed.domain,Composed.paid,state_mirror,iff_self,and_self]

theorem sweep_mirror (hn : 0 < n) (ha : a ≤ (n+1)/2) {R : Rows n a}
    (hr : Rooks R) (M : Mask) :
    guardedSweep (dom n) (budget n) false R a M =
      guardedSweep (dom n) (budget n) true R a (mirrorMask n M) := by
  have back (top : Bool) : Back (dom n) top R :=
    Composed.backwards hr ha (Weights.local_ok hn)
  have pay (top : Bool) : Pays (budget n) top R :=
    fun p hp _ hs => Heritage.pays (by omega) (Weights.piece_ok hn) hr hp hs
  rw [guarded_eq (back false) (pay false) le_rfl,
      guarded_eq (back true) (pay true) le_rfl,
      sweep_eq (hits_live false R),sweep_eq (hits_live true R)]
  simp only [(guards_mirror R a M).1,mirror_supported]

theorem table_mirror (hn : 0 < n) (ha : a ≤ (n+1)/2)
    {U : ℤ → Fin n → Prop} (hu : SymmetricRows U) (M : Mask) :
    rowsTable (placements a U false) (guardedCoeff (dom n) (budget n) false) M =
      rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true) (mirrorMask n M) := by
  rw [same_placements hu (by omega)]
  funext C
  unfold rowsTable Join.restrict
  split
  · unfold guardedCoeff
    refine sum_congr rfl ?_
    intro R hR
    exact sweep_mirror hn ha (mem_filter.mp (mem_filter.mp hR).1).2.2 M
  · rfl

theorem tables_count {b : ℕ} (k : ℕ) (U : ℤ → Fin n → Prop)
    (hcut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k
        (rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true) M)
        (rowsTable (placements b U false) (guardedCoeff (dom n) (budget n) false) M)) =
      ((Cells.placements U k).card : ℤ) := by
  rw [← DP622.cuts a b k U hcut ha hb]
  exact (reorder_rows k (placements a U true) (placements b U false)
    (guardedCoeff (dom n) (budget n) true) (guardedCoeff (dom n) (budget n) false)).symm

theorem count {β : Type} [LinearOrder β] (k : ℕ) (U : ℤ → Fin n → Prop)
    (hn : 0 < n) (hcut : a+a = n) (hu : SymmetricRows U) (key : Mask → β)
    (sep : ∀ M ∈ (center n a a).powerset,
      key M = key (mirrorMask n M) → M = mirrorMask n M) :
    let F := rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true)
    let T := fun M => sign M * pair k (F M) (F (mirrorMask n M))
    2 * (∑ M ∈ (center n a a).powerset with key M < key (mirrorMask n M), T M) +
      (∑ M ∈ (center n a a).powerset with M = mirrorMask n M, T M) =
      ((Cells.placements U k).card : ℤ) := by
  have ha : a ≤ (n+1)/2 := by omega
  rw [← tables_count k U hcut ha ha]
  simp only [table_mirror hn ha hu]
  exact (reflected_join k _ (mirrorMask n) key sign
    (rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true))
    (mirrorMask_center n a) (fun M _ => mirrorMask_inv n M) sep
    (fun M _ => mirrorMask_sign n M)).symm

def number (S : Finset Mask) (M : Mask) : ℕ :=
  if h : M ∈ S then (S.equivFin ⟨M,h⟩).val else 0

theorem number_sep (n a : ℕ) (M : Mask) (hm : M ∈ (center n a a).powerset) :
    number (center n a a).powerset M = number (center n a a).powerset (mirrorMask n M) →
      M = mirrorMask n M := by
  rw [number,number,dif_pos hm,dif_pos (mirrorMask_center n a M hm)]
  intro h
  exact congrArg Subtype.val ((center n a a).powerset.equivFin.injective (Fin.ext h))

theorem numbered_count (k : ℕ) (U : ℤ → Fin n → Prop)
    (hn : 0 < n) (hcut : a+a = n) (hu : SymmetricRows U) :
    let F := rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true)
    let S := (center n a a).powerset
    let j := number S
    let T := fun M => sign M * pair k (F M) (F (mirrorMask n M))
    2 * (∑ M ∈ S with j M < j (mirrorMask n M), T M) +
      (∑ M ∈ S with M = mirrorMask n M, T M) = ((Cells.placements U k).card : ℤ) :=
  count k U hn hcut hu (number _) (number_sep n a)

def merge (k : ℕ) (dense : Bool) (F G : Table n) : ℤ :=
  if dense then
    ∑ D, if D.card ≤ k then zeta F (k - D.card) (univ \ D) * G D else 0
  else
    ∑ C, F C * ∑ D ∈ (univ \ C).powerset, if C.card + D.card = k then G D else 0

theorem merge_eq (k : ℕ) (dense : Bool) (F G : Table n) :
    merge k dense F G = pair k F G := by
  cases dense
  · exact (pair_submasks k F G).symm
  · exact (pair_zeta k F G).symm

theorem adaptive_count {β : Type} [LinearOrder β] (k : ℕ) (U : ℤ → Fin n → Prop)
    (hn : 0 < n) (hcut : a+a = n) (hu : SymmetricRows U) (key : Mask → β)
    (sep : ∀ M ∈ (center n a a).powerset,
      key M = key (mirrorMask n M) → M = mirrorMask n M)
    (dense : Mask → Table n → Table n → Bool) :
    let F := rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true)
    let T := fun M => sign M * merge k (dense M (F M) (F (mirrorMask n M))) (F M) (F (mirrorMask n M))
    2 * (∑ M ∈ (center n a a).powerset with key M < key (mirrorMask n M), T M) +
      (∑ M ∈ (center n a a).powerset with M = mirrorMask n M, T M) =
      ((Cells.placements U k).card : ℤ) := by
  simp only [merge_eq]
  exact count k U hn hcut hu key sep

end

end DP622.Fast

/-! ## Extending prefixes at a fixed sweep height -/

namespace DP622.Grouped

open Finset Support Join
open scoped Classical
noncomputable section

variable {n A p : ℕ} {U : ℤ → Fin n → Prop} {top : Bool}
    {R : Rows n A} {o : Option (Fin n)}

def prefixes (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : Finset (Rows n A) :=
  (placements A U top).filter fun R => ∀ j : Fin A, p ≤ j.val → R j = none

def eligible (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) (C : Col n)
    (o : Option (Fin n)) : Prop :=
  match o with
  | none => True
  | some c => U (physical n top p) c ∧ c ∉ C

def extend (R : Rows n A) (hp : p < A) (o : Option (Fin n)) : Rows n A :=
  Function.update R ⟨p,hp⟩ o

def addCol (C : Col n) (o : Option (Fin n)) : Col n :=
  match o with
  | none => C
  | some c => insert c C

def incident (n : ℕ) (top : Bool) (p : ℕ) (o : Option (Fin n)) : Mask :=
  match o with
  | none => ∅
  | some c => through (physical n top p) c.val

theorem mem_prefixes :
    R ∈ prefixes A p U top ↔
      (Allowed U top R ∧ Rooks R) ∧ ∀ j : Fin A, p ≤ j.val → R j = none := by
  simp only [prefixes,placements,mem_filter,mem_univ,true_and]

theorem prefixes_zero (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) :
    prefixes A 0 U top = {fun _ => none} := by
  ext R
  rw [mem_prefixes,mem_singleton]
  constructor
  · exact fun h => funext fun j => h.2 j (Nat.zero_le _)
  · rintro rfl
    simp [Allowed,Rooks]

theorem prefixes_end (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) :
    prefixes A A U top = placements A U top := by
  ext R
  rw [prefixes,mem_filter]
  exact and_iff_left_of_imp fun _ j hj => False.elim (j.isLt.not_ge hj)

theorem used_prefixes (hR : R ∈ prefixes A p U top) :
    Heritage.used (Heritage.pref R p) = (columns R).image Fin.val := by
  ext i
  rw [Heritage.used_pref,mem_image]
  constructor
  · rintro ⟨j,_,c,hc,rfl⟩
    exact ⟨c,mem_columns.mpr ⟨j,hc⟩,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨j,hj⟩ := mem_columns.mp hc
    exact ⟨j,lt_of_not_ge (fun h => by rw [(mem_prefixes.mp hR).2 j h] at hj; contradiction),
      c,hj,rfl⟩

theorem hits_extend (top : Bool) (R : Rows n A) (hp : p < A) (o : Option (Fin n)) :
    hits top (extend R hp o) p = incident n top p o := by
  cases o <;> simp [hits,extend,hp,incident]

private theorem extend_cases (hp : p < A) {j : Fin A} {c : Fin n}
    (h : extend R hp o j = some c) :
    (j = ⟨p,hp⟩ ∧ o = some c) ∨ R j = some c := by
  by_cases hj : j = ⟨p,hp⟩
  · subst j
    exact Or.inl ⟨rfl,by simpa only [extend,Function.update_self] using h⟩
  · exact Or.inr (by simpa only [extend,Function.update_of_ne hj] using h)

theorem columns_extend (hp : p < A) (hR : R ∈ prefixes A p U top)
    (o : Option (Fin n)) :
    columns (extend R hp o) = addCol (columns R) o := by
  ext c
  have hc : c ∈ addCol (columns R) o ↔ o = some c ∨ c ∈ columns R := by
    cases o <;> simp [addCol,eq_comm]
  rw [hc,mem_columns,mem_columns]
  constructor
  · rintro ⟨j,hj⟩
    rcases extend_cases hp hj with ⟨_,he⟩ | he
    · exact Or.inl he
    · exact Or.inr ⟨j,he⟩
  · rintro (he | ⟨j,hj⟩)
    · exact ⟨⟨p,hp⟩,by simp [extend,he]⟩
    · have hne : j ≠ ⟨p,hp⟩ := by
        rintro rfl
        rw [(mem_prefixes.mp hR).2 _ le_rfl] at hj
        contradiction
      exact ⟨j,by rw [extend,Function.update_of_ne hne,hj]⟩

theorem mem_prefixes_extend (hp : p < A) (hR : R ∈ prefixes A p U top)
    (ho : eligible U top p (columns R) o) :
    extend R hp o ∈ prefixes A (p+1) U top := by
  obtain ⟨⟨ha,hr⟩,hs⟩ := mem_prefixes.mp hR
  have he (c : Fin n) (h : o = some c) :
      U (physical n top p) c ∧ c ∉ columns R := by
    subst o
    exact ho
  refine mem_prefixes.mpr ⟨⟨?_,?_⟩,?_⟩
  · intro j c hj
    rcases extend_cases hp hj with ⟨rfl,ho'⟩ | h
    · exact (he c ho').1
    · exact ha j c h
  · intro i j c hi hj
    rcases extend_cases hp hi with ⟨ei,hi'⟩ | hi' <;>
      rcases extend_cases hp hj with ⟨ej,hj'⟩ | hj'
    · exact ei.trans ej.symm
    · exact False.elim ((he c hi').2 (mem_columns.mpr ⟨j,hj'⟩))
    · exact False.elim ((he c hj').2 (mem_columns.mpr ⟨i,hi'⟩))
    · exact hr i j c hi' hj'
  · intro j hj
    have hne : j ≠ ⟨p,hp⟩ := fun h => (Nat.ne_of_gt hj) (congrArg Fin.val h)
    rw [extend,Function.update_of_ne hne]
    exact hs j (by omega)

theorem prefixes_parent (hp : p < A) {T : Rows n A}
    (hT : T ∈ prefixes A (p+1) U top) :
    extend T hp none ∈ prefixes A p U top ∧
      eligible U top p (columns (extend T hp none)) (T ⟨p,hp⟩) := by
  obtain ⟨⟨ha,hr⟩,hs⟩ := mem_prefixes.mp hT
  have old (j : Fin A) (c : Fin n) (h : extend T hp none j = some c) :
      j ≠ ⟨p,hp⟩ ∧ T j = some c := by
    by_cases hj : j = ⟨p,hp⟩
    · simp [extend,hj] at h
    · exact ⟨hj,by simpa only [extend,Function.update_of_ne hj] using h⟩
  refine ⟨mem_prefixes.mpr ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun j c hj => ha j c (old j c hj).2
  · exact fun i j c hi hj => hr i j c (old i c hi).2 (old j c hj).2
  · intro j hj
    by_cases h : j.val = p
    · rw [show j = ⟨p,hp⟩ from Fin.ext h,extend,Function.update_self]
    · rw [extend,Function.update_of_ne (show j ≠ ⟨p,hp⟩ from fun k => h (congrArg Fin.val k))]
      exact hs j (by omega)
  · cases h : T ⟨p,hp⟩ with
    | none => exact True.intro
    | some c =>
      refine ⟨ha _ _ h,?_⟩
      intro hc
      obtain ⟨j,hj⟩ := mem_columns.mp hc
      exact (old j c hj).1 (hr _ _ _ (old j c hj).2 h)

theorem sum_prefixes_succ (U : ℤ → Fin n → Prop) (top : Bool)
    (hp : p < A) (f : Rows n A → ℤ) :
    (∑ T ∈ prefixes A (p+1) U top, f T) =
      ∑ R ∈ prefixes A p U top, ∑ o : Option (Fin n),
        if eligible U top p (columns R) o then f (extend R hp o) else 0 := by
  rw [← sum_product',← sum_filter]
  symm
  refine sum_bij' (fun b _ => extend b.1 hp b.2)
    (fun T _ => (extend T hp none,T ⟨p,hp⟩)) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨h,ho⟩ := mem_filter.mp hb
    exact mem_prefixes_extend hp (mem_product.mp h).1 ho
  · intro T hT
    obtain ⟨h,ho⟩ := prefixes_parent hp hT
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h,mem_univ _⟩,ho⟩
  · rintro ⟨R,o⟩ hb
    have hR : R ∈ prefixes A p U top := (mem_product.mp (mem_filter.mp hb).1).1
    have hempty : R ⟨p,hp⟩ = none := (mem_prefixes.mp hR).2 _ le_rfl
    refine Prod.ext ?_ ?_
    · change extend (extend R hp o) hp none = R
      rw [extend,extend,Function.update_idem,← hempty,Function.update_eq_self]
    · exact Function.update_self _ _ _
  · intro T _
    change extend (extend T hp none) hp (T ⟨p,hp⟩) = T
    rw [extend,extend,Function.update_idem,Function.update_eq_self]
  · exact fun _ _ => rfl

theorem pref_extend (R : Rows n A) (hp : p < A) (o : Option (Fin n))
    {q : ℕ} (hq : q ≤ p) :
    Heritage.pref (extend R hp o) q = Heritage.pref R q := by
  funext i
  have hi : i.val < p := lt_of_lt_of_le i.isLt hq
  have ha := lt_trans hi hp
  have hne : (⟨i.val,ha⟩ : Fin A) ≠ ⟨p,hp⟩ :=
    fun h => hi.ne (congrArg Fin.val h)
  simp only [Heritage.pref,dif_pos ha,extend,Function.update_of_ne hne]

theorem guardedSweep_extend (top : Bool) (R : Rows n A) (hp : p < A)
    (o : Option (Fin n)) (M : Mask) :
    guardedSweep (Fast.dom n) (Fast.budget n) top (extend R hp o) p M =
      guardedSweep (Fast.dom n) (Fast.budget n) top R p M := by
  have guards (q : ℕ) (hq : q ≤ p) (L : Mask) :
      (Fast.dom n top (extend R hp o) q L ↔ Fast.dom n top R q L) ∧
      (Fast.budget n top (extend R hp o) q L ↔ Fast.budget n top R q L) :=
    Composed.invariance (Weights.W n) (Weights.a n) _ _
      (congrArg Heritage.used (pref_extend R hp o hq)) rfl
  suffices ∀ q ≤ p, ∀ L,
      guardedSweep (Fast.dom n) (Fast.budget n) top (extend R hp o) q L =
        guardedSweep (Fast.dom n) (Fast.budget n) top R q L from this p le_rfl M
  intro q
  induction q with
  | zero =>
    intro hq L
    simp only [guardedSweep,(guards 0 hq L).1,(guards 0 hq L).2]
  | succ q ih =>
    intro hq L
    have ha := lt_trans (show q < p from hq) hp
    have hne : (⟨q,ha⟩ : Fin A) ≠ ⟨p,hp⟩ :=
      fun h => (Nat.ne_of_lt hq) (congrArg Fin.val h)
    have hx : hits top (extend R hp o) q = hits top R q := by
      simp only [hits,dif_pos ha,extend,Function.update_of_ne hne]
    simp only [guardedSweep,(guards _ hq L).1,(guards _ hq L).2,hx,ih (Nat.le_of_lt hq)]

end

end DP622.Grouped

/-! ## Guards at the empty prefix -/

namespace DP622.Grouped

open Finset Support Heritage

theorem zero_guards {n A : ℕ} (top : Bool) (R : Rows n A) :
    Fast.dom n top R 0 ∅ ∧ Fast.budget n top R 0 ∅ := by
  have hu : used (pref R 0) = ∅ := by
    ext i
    simp [used_pref]
  have fits (C : Finset ℕ) : Fits n 0 C ∅ := by
    exact ⟨id,by simp [Set.InjOn]⟩
  have hh : 0 ≤ total (Weights.W n).h n :=
    sum_nonneg fun i hi => Weights.hh i (mem_range.mp hi)
  have hg : 0 ≤ total (Weights.W n).g n :=
    sum_nonneg fun i _ => Weights.g_nonneg _
  have he : 0 ≤ total (Weights.W n).e A := by
    refine sum_nonneg fun i _ => ?_
    exact Weights.e_nonneg (y := ((i : ℝ) + 1/2) / n) (by positivity)
  have hd : 0 ≤ diagBudget n (Weights.a n) :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => Weights.diag_nonneg _)
  simp only [Fast.dom,Fast.budget,Composed.domain,Composed.paid,Composed.state,hu,
    sum_empty,toKey,filter_empty,image_empty,Domain,fits,and_true]
  constructor
  · intro j hj
    have hz : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa [charge,bill,budget,total] using add_nonneg (add_nonneg (add_nonneg hh hg) hd) he
  · simpa [P,total] using hd

theorem empty_ok {n A : ℕ} (hn : 0 < n) (ha : A ≤ (n+1)/2) (top : Bool) :
    Fast.dom n top (fun _ : Fin A => (none : Option (Fin n))) 0 ∅ ∧
    Fast.budget n top (fun _ : Fin A => (none : Option (Fin n))) 0 ∅ := by
  refine ⟨(zero_guards top _).1,?_⟩
  refine Heritage.pays (by omega) (Weights.piece_ok hn) ?_ (Nat.zero_le A) ?_
  · simp [Rooks]
  · exact ⟨fun _ _ _ h => False.elim (Nat.not_lt_zero _ h),empty_subset _,empty_subset _⟩

end DP622.Grouped

/-! ## Emissions and sparse aggregation -/

namespace DP622.Grouped

open Finset Support Join
open scoped Classical
noncomputable section

theorem prior_scatter (X V M : Mask) (F : Mask → ℤ)
    (hF : ∀ I, I ∉ V.powerset → F I = 0) :
    (∑ J ∈ X.powerset, sign J * F (prior X M J)) =
      ∑ I ∈ V.powerset, ∑ O ∈ X.powerset,
        if M = (I \ X) ∪ O then sign (I ∩ X) * F I else 0 := by
  calc
    _ = ∑ J ∈ X.powerset, ∑ I ∈ V.powerset,
          if I = prior X M J then sign J * F I else 0 := by
      refine sum_congr rfl fun J _ => ?_
      rw [sum_ite_eq']
      split
      · rfl
      · rename_i h
        rw [hF _ h,mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      have hc : I ∩ X ∈ X.powerset := mem_powerset.mpr inter_subset_right
      have ho : M ∩ X ∈ X.powerset := mem_powerset.mpr inter_subset_right
      rw [sum_eq_single_of_mem (I ∩ X) hc]
      · rw [sum_eq_single_of_mem (M ∩ X) ho]
        · have hs : I = prior X M (I ∩ X) ↔ M = (I \ X) ∪ (M ∩ X) := by
            have hh := step_iff (I := I) (M := M) (O := M ∩ X) (mem_powerset.mp hc)
            simpa only [Step,inter_subset_right,true_and,and_true] using hh.symm
          simp only [hs]
        · intro O hO hne
          apply if_neg
          intro h
          exact hne ((step_iff (mem_powerset.mp hc)).mp
            ⟨⟨mem_powerset.mp hO,h⟩,rfl⟩).2
      · intro J hJ hne
        apply if_neg
        intro h
        exact hne ((step_iff (I := I) (M := M) (O := M ∩ X)
          (mem_powerset.mp hJ)).mpr ⟨h,rfl⟩).2.symm

theorem sum_flatMap_toList {α β : Type} (a : Finset α) (g : α → List β) (f : β → ℤ) :
    ((a.toList.flatMap g).map f).sum = ∑ i ∈ a, ((g i).map f).sum := by
  have he (l : List α) :
      ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [he,sum_map_toList]

theorem sum_flatMap_map {α β γ : Type} (a : Finset α) (b : α → Finset β)
    (g : α → β → γ) (f : γ → ℤ) :
    ((a.toList.flatMap fun i => (b i).toList.map (g i)).map f).sum =
      ∑ i ∈ a, ∑ j ∈ b i, f (g i j) := by
  rw [sum_flatMap_toList]
  simp only [List.map_map,Function.comp_def,sum_map_toList]

variable {n : ℕ}

abbrev Sparse (n : ℕ) := (Col n × Mask) →₀ ℤ

def collect (es : List ((Col n × Mask) × ℤ)) : Sparse n :=
  (es.map fun e => Finsupp.single e.1 e.2).sum

theorem collect_apply (es : List ((Col n × Mask) × ℤ)) (y : Col n × Mask) :
    collect es y = (es.map fun e => if y = e.1 then e.2 else 0).sum := by
  unfold collect
  induction es with
  | nil => exact Finsupp.zero_apply
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Finsupp.add_apply,Finsupp.single_apply,ih,
      eq_comm (a := e.1) (b := y)]

theorem collect_perm {es es' : List ((Col n × Mask) × ℤ)} (hp : es.Perm es') :
    collect es = collect es' :=
  (hp.map fun e : (Col n × Mask) × ℤ => Finsupp.single e.1 e.2).sum_eq

def distribute (T : Sparse n) (emit : Col n × Mask → List ((Col n × Mask) × ℤ)) :
    Sparse n :=
  collect (T.support.toList.flatMap fun x => (emit x).map fun e => (e.1,e.2 * T x))

theorem distribute_apply (T : Sparse n)
    (emit : Col n × Mask → List ((Col n × Mask) × ℤ))
    (s : Finset (Col n × Mask)) (hs : T.support ⊆ s) (y : Col n × Mask) :
    distribute T emit y =
      ∑ x ∈ s, ((emit x).map fun e => if y = e.1 then e.2 * T x else 0).sum := by
  rw [distribute,collect_apply,sum_flatMap_toList]
  simp only [List.map_map,Function.comp_def]
  refine sum_subset hs ?_
  intro x _ hx
  simp only [Finsupp.notMem_support_iff.mp hx,mul_zero,ite_self,List.sum_map_zero]

theorem distribute_mem_support (T : Sparse n)
    (emit : Col n × Mask → List ((Col n × Mask) × ℤ)) (y : Col n × Mask) :
    y ∈ (distribute T emit).support ↔
      (∑ x ∈ T.support, ((emit x).map fun e => if y = e.1 then e.2 * T x else 0).sum) ≠ 0 := by
  rw [Finsupp.mem_support_iff,distribute_apply T emit T.support (Subset.refl _)]

abbrev EmissionBlock (n : ℕ) := (Col n × Mask) × List ℤ

def expandBlocks (bs : List (EmissionBlock n)) : List ((Col n × Mask) × ℤ) :=
  bs.flatMap fun b => b.2.map fun z => (b.1,z)

def compactBlocks (bs : List (EmissionBlock n)) : List ((Col n × Mask) × ℤ) :=
  (bs.filter fun b => b.2.sum != 0).map fun b => (b.1,b.2.sum)

theorem collect_blocks (bs : List (EmissionBlock n)) :
    collect (expandBlocks bs) = collect (compactBlocks bs) := by
  refine Finsupp.ext fun y => ?_
  rw [collect_apply,collect_apply,expandBlocks,compactBlocks]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.filter_cons]
    by_cases hz : b.2.sum = 0 <;> by_cases hy : y = b.1 <;>
      simp [List.map_map,Function.comp_def,hz,hy]

private theorem collect_explicit (es : List ((Col n × Mask) × ℤ))
    (hd : (es.map Prod.fst).Nodup) (hz : ∀ e ∈ es, e.2 ≠ 0) (y : Col n × Mask) (z : ℤ) :
    (y,z) ∈ es ↔ y ∈ (collect es).support ∧ collect es y = z := by
  rw [Finsupp.mem_support_iff]
  induction es with
  | nil => simp [collect_apply]
  | cons e es ih =>
    obtain ⟨hne,hd'⟩ := List.nodup_cons.mp hd
    have hh : collect (e :: es) y = (if y = e.1 then e.2 else 0) + collect es y := by
      simp only [collect_apply,List.map_cons,List.sum_cons]
    rw [hh]
    by_cases hy : y = e.1
    · have hnot : y ∉ es.map Prod.fst := hy.symm ▸ hne
      have hno : (y,z) ∉ es := fun h => hnot (List.mem_map_of_mem h)
      have hc : collect es y = 0 := by
        rw [collect_apply]
        refine List.sum_eq_zero fun w hw => ?_
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
        exact if_neg fun he => hnot (List.mem_map.mpr ⟨a,ha,he.symm⟩)
      have he := hz e List.mem_cons_self
      rw [if_pos hy,hc,add_zero,List.mem_cons,or_iff_left hno,and_iff_right he]
      rcases e with ⟨a,w⟩
      simp only [Prod.mk.injEq,hy,true_and,eq_comm]
    · have hno : (y,z) ≠ e := fun h => hy (congrArg Prod.fst h)
      rw [List.mem_cons,or_iff_right hno,if_neg hy,zero_add]
      exact ih hd' (fun a ha => hz a (List.mem_cons_of_mem _ ha))

theorem compact_spec (es : List ((Col n × Mask) × ℤ)) (bs : List (EmissionBlock n))
    (hp : es.Perm (expandBlocks bs)) (hd : (bs.map Prod.fst).Nodup) :
    ((compactBlocks bs).map Prod.fst).Nodup ∧
      ∀ y z, (y,z) ∈ compactBlocks bs ↔ y ∈ (collect es).support ∧ collect es y = z := by
  have hn : ((compactBlocks bs).map Prod.fst).Nodup := by
    rw [compactBlocks,List.map_map]
    exact (List.filter_sublist.map Prod.fst).nodup hd
  refine ⟨hn,?_⟩
  rw [collect_perm hp,collect_blocks]
  apply collect_explicit _ hn
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact bne_iff_ne.mp (List.mem_filter.mp hb).2

end

end DP622.Grouped

/-! ## The last row of the longer half and reuse of the shorter prefix -/

namespace DP622.Last

open Finset Support Join Fast
open scoped Classical
noncomputable section

variable {n a b : ℕ} {top : Bool} {R : Rows n a} {T : Rows n b} {M : Mask}

private theorem pays (hn : 0 < n) (ha : a ≤ (n+1)/2) (hr : Rooks R) :
    Pays (budget n) top R :=
  fun _ hp _ hs => Heritage.pays (by omega) (Weights.piece_ok hn) hr hp hs

def finish (T : Rows n b) (M : Mask) : ℤ :=
  if b = 0 then if M = ∅ then 1 else 0
  else if M ⊆ live n false b then
    ∑ J ∈ (hits false T (b-1)).powerset, sign J *
      guardedSweep (dom n) (budget n) false T (b-1) (prior (hits false T (b-1)) M J)
  else 0

theorem finish_eq (hn : 0 < n) (hb : b ≤ (n+1)/2) (rt : Rooks T)
    (hd : dom n false T b M) :
    guardedSweep (dom n) (budget n) false T b M = finish T M := by
  have back : Back (dom n) false T := Composed.backwards rt hb (Weights.local_ok hn)
  have pay : Pays (budget n) false T := pays hn hb rt
  rw [guarded_eq back pay le_rfl, if_pos hd]
  cases b with
  | zero => simp [sweep,finish]
  | succ p =>
    simp only [sweep,finish,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one]
    by_cases hm : M ⊆ live n false (p+1)
    case neg => simp [hm]
    rw [if_pos hm,if_pos hm]
    refine sum_congr rfl ?_
    intro J hJ
    have hj := mem_powerset.mp hJ
    rw [guarded_eq back pay (Nat.le_succ p)]
    by_cases hl : prior (hits false T p) M J ⊆ live n false p ∧
        prior (hits false T p) M J ⊆ touched (hits false T) p
    · have ht := ((prior_live_iff (hits_live false T) hm hj).mp hl).1
      rw [if_pos (back p (Nat.lt_succ_self p) M J hm ht hd hj hl.1 hl.2)]
    · rw [sweep_eq (hits_live false T)]
      simp [Supported,hl]

theorem product (hn : 0 < n) (cut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2)
    (rr : Rooks R) (rt : Rooks T) (hd : Disjoint (columns R) (columns T)) (M : Mask) :
    guardedSweep (dom n) (budget n) true R a M *
      guardedSweep (dom n) (budget n) false T b M =
    guardedSweep (dom n) (budget n) true R a M * finish T M := by
  by_cases nz : guardedSweep (dom n) (budget n) true R a M = 0
  · rw [nz,zero_mul,zero_mul]
  have sr : Supported (live n true) (hits true R) a M := by
    have back : Back (dom n) true R := Composed.backwards rr ha (Weights.local_ok hn)
    rw [guarded_eq back (pays hn ha rr) le_rfl,sweep_eq (hits_live true R)] at nz
    by_contra ht
    simp [ht] at nz
  apply congrArg (fun z : ℤ => guardedSweep (dom n) (budget n) true R a M * z)
  by_cases hm : M ⊆ live n false b
  · apply finish_eq hn hb rt
    simp only [dom,Composed.domain,Composed.state,Heritage.pref_self]
    exact Heritage.domain_from_opposite (top:=false) (show b+a = n by omega)
      (Weights.piece_ok hn) Weights.hh hm rr hd.symm sr
  · have hz : guardedSweep (dom n) (budget n) false T b M = 0 := by
      by_contra h
      exact hm (guarded_possible h).1
    have he : M ≠ ∅ := by
      rintro rfl
      exact hm (empty_subset _)
    simp [hz,finish,hm,he]

def finalCoeff (F : Finset (Rows n b)) (M : Mask) : ℤ :=
  ∑ T ∈ F, finish T M

theorem count (k : ℕ) (U : ℤ → Fin n → Prop)
    (hn : 0 < n) (cut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true) M)
        (rowsTable (placements b U false) finalCoeff M)) =
      ((Cells.placements U k).card : ℤ) := by
  rw [← Fast.tables_count k U cut ha hb]
  symm
  refine sum_congr rfl fun M _ => congrArg (fun z : ℤ => sign M * z) ?_
  unfold pair
  refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
  by_cases hc : Compatible k C D
  case neg => rw [if_neg hc,if_neg hc]
  rw [if_pos hc,if_pos hc]
  unfold rowsTable Join.restrict
  split
  case isFalse => rw [zero_mul,zero_mul]
  split
  case isFalse => rw [mul_zero]
  unfold guardedCoeff finalCoeff
  rw [sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro R hR
  rw [mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨hR',eqR⟩ := mem_filter.mp hR
  obtain ⟨hT',eqT⟩ := mem_filter.mp hT
  apply product hn cut ha hb (mem_filter.mp hR').2.2 (mem_filter.mp hT').2.2 _ M
  rw [eqR,eqT]
  exact hc.1

def wide (n b : ℕ) : Guard n :=
  fun top R p I =>
    Heritage.Domain n b p (Weights.W n) (Heritage.diagBudget n (Weights.a n))
      (Heritage.used (Heritage.pref R p)) (Composed.state (Weights.W n) top R p I)

theorem wide_prefix (hab : a ≤ b) (top : Bool) (T : Rows n b) (M : Mask) :
    guardedSweep (dom n) (budget n) top T a M =
      guardedSweep (wide n b) (budget n) top (Heritage.pref T a) a M := by
  have hpref (p : ℕ) (hp : p ≤ a) :
      Heritage.pref (Heritage.pref T a) p = Heritage.pref T p := by
    funext i
    simp [Heritage.pref,lt_of_lt_of_le i.isLt hp]
  suffices h : ∀ p ≤ a, ∀ I, guardedSweep (dom n) (budget n) top T p I =
      guardedSweep (wide n b) (budget n) top (Heritage.pref T a) p I from h a le_rfl M
  intro p hp I
  induction p generalizing I with
  | zero =>
    simp only [guardedSweep,wide,dom,budget,Composed.domain,Composed.paid,
      Composed.state,hpref _ hp]
    split
    · exact if_pos (by assumption)
    · exact if_neg (by assumption)
  | succ p ih =>
    rw [guardedSweep,guardedSweep,Heritage.pref_hits top hab hp]
    simp only [wide,dom,budget,Composed.domain,Composed.paid,Composed.state,hpref _ hp]
    split
    · refine sum_congr rfl ?_
      intro J _
      exact congrArg (fun z : ℤ => sign J * z) (ih (by omega) _)
    · rfl

theorem wide_of_dom {p : ℕ} (hab : a ≤ b) (hd : dom n top R p M) :
    wide n b top R p M := by
  refine ⟨?_,hd.2⟩
  intro j hj
  apply (hd.1 j hj).trans
  unfold Heritage.budget
  apply sub_le_sub_right
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right (Nat.sub_le_sub_right hab p) j))
  intro i _ _
  change 0 ≤ Weights.e (((i : ℝ)+1/2)/n)
  exact Weights.e_nonneg
    (div_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _))

def passes (a : ℕ) (top : Bool) (C : Col n) (M : Mask) : Prop :=
  let W := Weights.W n
  let D := Heritage.diagBudget n (Weights.a n)
  let cols := C.image Fin.val
  let K := Heritage.toKey n top a M (∑ i ∈ cols, W.h i)
  Heritage.Domain n a a W D cols K ∧ Heritage.P a W D K

theorem passes_iff (R : Rows n a) (M : Mask) :
    passes a top (columns R) M ↔ dom n top R a M ∧ budget n top R a M := by
  simp only [passes,dom,budget,Composed.domain,Composed.paid,Composed.state,
    Heritage.pref_self,Heritage.used]

theorem recover (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ (n+1)/2) (rr : Rooks R)
    (top : Bool) (M : Mask) :
    guardedSweep (dom n) (budget n) top R a M =
      if passes a top (columns R) M then guardedSweep (wide n b) (budget n) top R a M
      else 0 := by
  have ha := hab.trans hb
  have back : Back (dom n) top R := Composed.backwards rr ha (Weights.local_ok hn)
  have pay : Pays (budget n) top R := pays hn ha rr
  have broad : Back (wide n b) top R := by
    intro p hp I J hm ht hs hj hi hu
    exact Heritage.domain_inherits hb (lt_of_lt_of_le hp hab) (Weights.local_ok hn)
      (Composed.edge _ rr hp hm ht hj hi hu) hs
  rw [passes_iff,guarded_eq back pay le_rfl,guarded_eq broad pay le_rfl,
    sweep_eq (hits_live top R)]
  by_cases hs : Supported (live n top) (hits top R) a M
  case neg => simp [hs]
  have ok := pay a le_rfl M hs
  by_cases hd : dom n top R a M
  · simp [hd,ok,wide_of_dom hab hd]
  · simp [hd]

def recovered (a b : ℕ) (U : ℤ → Fin n → Prop) (M : Mask) : Table n :=
  fun C => if passes a false C (mirrorMask n M) then
    rowsTable (placements a U false) (guardedCoeff (wide n b) (budget n) false)
      (mirrorMask n M) C
  else 0

theorem reuse (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ (n+1)/2)
    {U : ℤ → Fin n → Prop} (hu : SymmetricRows U) (M : Mask) :
    rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true) M =
      recovered a b U M := by
  have h := table_mirror hn (hab.trans hb) hu (mirrorMask n M)
  rw [mirrorMask_inv] at h
  rw [← h]
  funext C
  unfold recovered rowsTable Join.restrict
  split
  case isFalse => split <;> rfl
  unfold guardedCoeff
  rw [ite_sum_zero]
  refine sum_congr rfl ?_
  intro R hR
  obtain ⟨hr,eq⟩ := mem_filter.mp hR
  rw [recover hn hab hb (mem_filter.mp hr).2.2,eq]

theorem odd_count (k : ℕ) (U : ℤ → Fin n → Prop)
    (cut : a+b = n) (odd : b = a+1) (hu : SymmetricRows U) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (recovered a b U M) (rowsTable (placements b U false) finalCoeff M)) =
      ((Cells.placements U k).card : ℤ) := by
  have hn : 0 < n := by omega
  have hb : b ≤ (n+1)/2 := by omega
  rw [← count k U hn cut (by omega) hb]
  simp only [reuse hn (show a ≤ b by omega) hb hu]

open Grouped

variable {U : ℤ → Fin n → Prop}

private theorem pref_placement (h : T ∈ placements b U top) (a : ℕ) :
    Heritage.pref T a ∈ placements a U top := by
  obtain ⟨_,ha,rr⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_univ _,?_,Heritage.pref_rooks rr _⟩
  intro i c hic
  unfold Heritage.pref at hic
  split at hic
  · exact ha _ _ hic
  · contradiction

private theorem pref_mem (h : R ∈ placements a U top) (b : ℕ) :
    Heritage.pref R b ∈ prefixes b a U top :=
  mem_filter.mpr ⟨pref_placement h b, fun j hj => by simp [Heritage.pref,not_lt.mpr hj]⟩

private theorem pref_columns (h : T ∈ prefixes b a U top) :
    columns (Heritage.pref T a) = columns T := by
  ext c
  rw [mem_columns,mem_columns]
  constructor
  · rintro ⟨i,hi⟩
    unfold Heritage.pref at hi
    split at hi
    · exact ⟨_,hi⟩
    · contradiction
  · rintro ⟨i,hi⟩
    have hl : i.val < a := by
      by_contra! hle
      rw [(mem_prefixes.mp h).2 i hle] at hi
      contradiction
    exact ⟨⟨i.val,hl⟩,by simp [Heritage.pref,i.isLt,hi]⟩

private theorem trim_pad (hab : a ≤ b) (R : Rows n a) :
    Heritage.pref (Heritage.pref R b) a = R := by
  funext i
  simp [Heritage.pref,lt_of_lt_of_le i.isLt hab,i.isLt]

private theorem pad_trim (h : T ∈ prefixes b a U top) :
    Heritage.pref (Heritage.pref T a) b = T := by
  funext i
  by_cases hi : i.val < a
  · simp [Heritage.pref,hi,i.isLt]
  · simp [Heritage.pref,hi,(mem_prefixes.mp h).2 i (not_lt.mp hi)]

def layer (b p : ℕ) (U : ℤ → Fin n → Prop) (M : Mask) : Table n :=
  fun C => ∑ T ∈ prefixes b p U false with columns T = C,
    guardedSweep (dom n) (budget n) false T p M

theorem prefix_table (hab : a ≤ b) (U : ℤ → Fin n → Prop) (M : Mask) :
    rowsTable (placements a U false) (guardedCoeff (wide n b) (budget n) false) M =
      layer b a U M := by
  funext C
  trans ∑ R ∈ placements a U false with columns R = C,
    guardedSweep (wide n b) (budget n) false R a M
  · unfold rowsTable Join.restrict guardedCoeff
    split
    · rfl
    next hc =>
      symm
      refine sum_eq_zero ?_
      intro R hR
      exact False.elim (hc (mem_image.mpr ⟨R,mem_filter.mp hR⟩))
  symm
  unfold layer
  refine sum_bij' (fun T _ => Heritage.pref T a) (fun R _ => Heritage.pref R b)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨ht,hc⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨pref_placement (mem_filter.mp ht).1 a,(pref_columns ht).trans hc⟩
  · intro R hR
    obtain ⟨hr,hc⟩ := mem_filter.mp hR
    have hs := pref_mem hr b
    refine mem_filter.mpr ⟨hs,?_⟩
    rw [← pref_columns hs,trim_pad hab,hc]
  · exact fun _ hT => pad_trim (mem_filter.mp hT).1
  · exact fun R _ => trim_pad hab R
  · exact fun T _ => wide_prefix hab false T M

def short (b a : ℕ) (U : ℤ → Fin n → Prop) (M : Mask) : Table n :=
  fun C => if passes a false C (mirrorMask n M)
    then layer b a U (mirrorMask n M) C else 0

theorem reuse_layer (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ (n+1)/2)
    (hu : SymmetricRows U) (M : Mask) :
    rowsTable (placements a U true) (guardedCoeff (dom n) (budget n) true) M =
      short b a U M := by
  rw [reuse hn hab hb hu]
  funext C
  unfold recovered short
  rw [prefix_table hab]

theorem odd_layer_count (k : ℕ) (U : ℤ → Fin n → Prop)
    (cut : a+b = n) (odd : b = a+1) (hu : SymmetricRows U) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (short b a U M) (rowsTable (placements b U false) finalCoeff M)) =
      ((Cells.placements U k).card : ℤ) := by
  have hn : 0 < n := by omega
  have hb : b ≤ (n+1)/2 := by omega
  rw [← count k U hn cut (by omega) hb]
  simp only [reuse_layer hn (show a ≤ b by omega) hb hu]

end

end DP622.Last

/-! ## Aggregating before the next row and querying by mask -/

namespace DP622.Grouped

open Finset Support Join
open scoped Classical
noncomputable section

variable {n A p a b : ℕ} {U : ℤ → Fin n → Prop} {top : Bool}

def keep (A p : ℕ) (top : Bool) (C : Col n) (M : Mask) : Prop :=
  let W := Weights.W n
  let D := Heritage.diagBudget n (Weights.a n)
  let cols := C.image Fin.val
  let K := Heritage.toKey n top p M (∑ i ∈ cols, W.h i)
  Heritage.Domain n A p W D cols K ∧ Heritage.P p W D K ∧ M ⊆ live n top p

theorem keep_iff {R : Rows n A} (hR : R ∈ prefixes A p U top) (M : Mask) :
    keep A p top (columns R) M ↔
      Fast.dom n top R p M ∧ Fast.budget n top R p M ∧ M ⊆ live n top p := by
  simp only [keep,Fast.dom,Fast.budget,Composed.domain,Composed.paid,Composed.state,
    used_prefixes hR]

def byRows (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (C : Col n) (M : Mask) : ℤ :=
  ∑ R ∈ prefixes A p U top with columns R = C,
    guardedSweep (Fast.dom n) (Fast.budget n) top R p M

theorem byRows_live (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (C : Col n)
    (I : Mask) (hI : I ∉ (live n top p).powerset) : byRows A p U top C I = 0 := by
  apply sum_eq_zero
  intro R _
  by_contra h
  exact hI (mem_powerset.mpr (guarded_possible h).1)

def pull (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ)
    (K : Col n → Mask → Prop) (f : Col n → Mask → ℤ) (D : Col n) (M : Mask) : ℤ :=
  ∑ C : Col n, ∑ o : Option (Fin n),
    if eligible U top p C o ∧ addCol C o = D ∧ K D M then
      ∑ J ∈ (incident n top p o).powerset, sign J * f C (prior (incident n top p o) M J)
    else 0

theorem regroup (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A)
    (K : Col n → Mask → Prop) (g : Rows n A → Mask → ℤ) (D : Col n) (M : Mask)
    (hg : ∀ R ∈ prefixes A p U top, ∀ o, eligible U top p (columns R) o →
      g (extend R hp o) M =
        if K (addCol (columns R) o) M then
          ∑ J ∈ (incident n top p o).powerset, sign J *
            guardedSweep (Fast.dom n) (Fast.budget n) top R p (prior (incident n top p o) M J)
        else 0) :
    (∑ T ∈ prefixes A (p+1) U top with columns T = D, g T M) =
      pull U top p K (byRows A p U top) D M := by
  rw [sum_filter,sum_prefixes_succ U top hp,
      ← sum_fiberwise (prefixes A p U top) columns]
  unfold pull
  refine sum_congr rfl fun C _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  trans ∑ R ∈ prefixes A p U top with columns R = C,
    if eligible U top p C o ∧ addCol C o = D ∧ K D M then
      ∑ J ∈ (incident n top p o).powerset, sign J *
        guardedSweep (Fast.dom n) (Fast.budget n) top R p (prior (incident n top p o) M J)
    else 0
  · refine sum_congr rfl ?_
    intro R hR
    obtain ⟨hr,hc⟩ := mem_filter.mp hR
    subst C
    by_cases he : eligible U top p (columns R) o
    · rw [if_pos he,columns_extend hp hr,hg R hr o he]
      by_cases h : addCol (columns R) o = D
      · simp only [he,h,true_and,↓reduceIte]
      · simp [h]
    · simp [he]
  · rw [sum_ite_irrel]
    simp only [sum_const_zero]
    split
    · rw [sum_comm]
      simp only [byRows,mul_sum]
    · rfl

theorem byRows_succ (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A)
    (D : Col n) (M : Mask) :
    byRows A (p+1) U top D M =
      pull U top p (keep A (p+1) top) (byRows A p U top) D M := by
  refine regroup U top hp _ (fun R => guardedSweep (Fast.dom n) (Fast.budget n) top R (p+1))
    D M ?_
  intro R hR o ho
  have hk := keep_iff (mem_prefixes_extend hp hR ho) M
  rw [columns_extend hp hR] at hk
  simp only [guardedSweep,hk,hits_extend,guardedSweep_extend]

def emit (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool)
    (x : Col n × Mask) : List ((Col n × Mask) × ℤ) :=
  (univ : Finset (Option (Fin n))).toList.flatMap fun o =>
    let X := incident n top p o
    let V := addCol x.1 o
    (X.powerset.filter fun O => eligible U top p x.1 o ∧
        keep A (p+1) top V ((x.2 \ X) ∪ O)).toList.map fun O =>
      ((V,(x.2 \ X) ∪ O),sign (x.2 ∩ X))

theorem distribute_eq (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A)
    (T : Sparse n) (ht : ∀ C M, T (C,M) = byRows A p U top C M)
    (D : Col n) (M : Mask) :
    distribute T (emit A p U top) (D,M) = byRows A (p+1) U top D M := by
  have hs : T.support ⊆ univ ×ˢ (live n top p).powerset := by
    rintro ⟨C,I⟩ h
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    by_contra hi
    exact (Finsupp.mem_support_iff.mp h) ((ht C I).trans (byRows_live A p U top C I hi))
  rw [byRows_succ U top hp,distribute_apply _ _ _ hs,sum_product]
  unfold pull
  refine sum_congr rfl fun C _ => ?_
  simp only [emit,sum_flatMap_toList,List.map_map,Function.comp_def,sum_map_toList,ht]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [prior_scatter _ _ _ _ (byRows_live A p U top C)]
  simp only [sum_filter,Prod.mk.injEq]
  by_cases e : eligible U top p C o ∧ addCol C o = D ∧ keep A (p+1) top D M
  · rw [if_pos e]
    refine sum_congr rfl fun I _ => sum_congr rfl fun O _ => ?_
    obtain ⟨he,hc,hk⟩ := e
    subst D
    by_cases hm : M = (I \ incident n top p o) ∪ O
    · subst M
      simp only [he,hk,and_self,↓reduceIte]
    · simp [hm]
  · rw [if_neg e]
    refine sum_eq_zero fun I _ => sum_eq_zero fun O _ => ?_
    split
    · next h =>
        split
        · next h' =>
            exact False.elim (e ⟨h.1,h'.1.symm,by rw [h'.1,h'.2]; exact h.2⟩)
        · rfl
    · rfl

def run (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : ℕ → Sparse n
  | 0 => Finsupp.single (∅,∅) 1
  | p+1 => distribute (run A U top p) (emit A p U top)

theorem run_eq (U : ℤ → Fin n → Prop) (top : Bool) (hp : p ≤ A) (C : Col n) (M : Mask) :
    run A U top p (C,M) = byRows A p U top C M := by
  induction p generalizing C M with
  | zero =>
    have hh := zero_guards top (fun _ : Fin A => (none : Option (Fin n)))
    have hc : columns (fun _ : Fin A => (none : Option (Fin n))) = ∅ := by
      ext c
      simp [mem_columns]
    rw [run,Finsupp.single_apply,byRows,prefixes_zero,sum_filter,sum_singleton,hc]
    by_cases hx : C = ∅
    · subst C
      by_cases hm : M = ∅
      · subst M
        simp [guardedSweep,hh.1,hh.2]
      · simp [guardedSweep,hm,Ne.symm hm]
    · simp [hx, Ne.symm hx]
  | succ p ih =>
    rw [run]
    exact distribute_eq U top hp _ (ih (Nat.le_of_succ_le hp)) C M

def atMask (T : Sparse n) (M : Mask) : Table n := fun C => T (C,M)

theorem table_eq (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (M : Mask) :
    atMask (run A U top A) M =
      rowsTable (placements A U top) (guardedCoeff (Fast.dom n) (Fast.budget n) top) M := by
  funext C
  rw [atMask,run_eq U top le_rfl,byRows,prefixes_end]
  unfold rowsTable Join.restrict guardedCoeff
  split
  · rfl
  next hc =>
    refine sum_eq_zero fun R hR => ?_
    exact False.elim (hc (mem_image.mpr ⟨R,mem_filter.mp hR⟩))

theorem count (k : ℕ) (U : ℤ → Fin n → Prop)
    (cut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (atMask (run a U true a) M) (atMask (run b U false b) M)) =
      ((Cells.placements U k).card : ℤ) := by
  simp only [table_eq]
  exact Fast.tables_count k U cut ha hb

def bucket (T : Sparse n) (I : Mask) : Finset (Col n) :=
  (T.support.filter fun x => x.2 = I).image Prod.fst

theorem mem_bucket (T : Sparse n) (I : Mask) (C : Col n) :
    C ∈ bucket T I ↔ T (C,I) ≠ 0 := by
  rw [bucket,mem_image]
  constructor
  · rintro ⟨⟨D,J⟩,h,rfl⟩
    obtain ⟨hT,rfl⟩ := mem_filter.mp h
    exact Finsupp.mem_support_iff.mp hT
  · intro h
    exact ⟨(C,I),mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,rfl⟩,rfl⟩

def query (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ)
    (K : Col n → Mask → Prop) (T : Sparse n) (M : Mask) : Table n := fun D =>
  ∑ o : Option (Fin n), ∑ J ∈ (incident n top p o).powerset,
    let I := prior (incident n top p o) M J
    ∑ C ∈ bucket T I, if eligible U top p C o ∧ addCol C o = D ∧ K D M then
      sign J * T (C,I) else 0

theorem query_eq (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ)
    (K : Col n → Mask → Prop) (T : Sparse n) (M : Mask) (D : Col n) :
    query U top p K T M D = pull U top p K (fun C I => T (C,I)) D M := by
  unfold pull query
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  conv_rhs =>
    arg 2
    ext C
    rw [← sum_const_zero (s := (incident n top p o).powerset) (M := ℤ),← sum_ite_irrel]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_subset (subset_univ _) ?_
  intro C _ hc
  rw [mem_bucket,not_ne_iff] at hc
  simp [hc]

theorem query_step (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A) (M : Mask) :
    query U top p (keep A (p+1) top) (run A U top p) M =
      atMask (run A U top (p+1)) M := by
  funext D
  rw [query_eq,atMask,run_eq U top hp,byRows_succ U top hp]
  simp only [run_eq U top hp.le]

def finalGroup (a : ℕ) (U : ℤ → Fin n → Prop) (T : Sparse n) (M : Mask) : Table n :=
  query U false a (fun _ N => N ⊆ live n false (a+1)) T M

theorem final_eq (a : ℕ) (U : ℤ → Fin n → Prop) (M : Mask) :
    finalGroup a U (run (a+1) U false a) M =
      rowsTable (placements (a+1) U false) Last.finalCoeff M := by
  funext D
  rw [finalGroup,query_eq]
  simp only [run_eq U false (Nat.le_succ a)]
  have he := regroup U false (Nat.lt_succ_self a)
    (fun _ N => N ⊆ live n false (a+1)) Last.finish D M (by
      intro R hR o ho
      simp only [Last.finish,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,
        hits_extend,guardedSweep_extend]
      by_cases hm : M ⊆ live n false (a+1)
      · rw [if_pos hm,if_pos hm]
      · rw [if_neg hm,if_neg hm])
  rw [← he,prefixes_end]
  unfold rowsTable Join.restrict Last.finalCoeff
  split
  · rfl
  next hc =>
    refine sum_eq_zero fun R hR => ?_
    exact False.elim (hc (mem_image.mpr ⟨R,mem_filter.mp hR⟩))

theorem pair_entry (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (C D : Col n) (hd : Disjoint C D) (M : Mask) :
    run a U true a (C,M) * run (a+1) U false (a+1) (D,M) =
      run a U true a (C,M) * finalGroup a U (run (a+1) U false a) M D := by
  change atMask (run a U true a) M C * atMask (run (a+1) U false (a+1)) M D =
    atMask (run a U true a) M C * finalGroup a U (run (a+1) U false a) M D
  rw [table_eq,table_eq,final_eq]
  unfold rowsTable Join.restrict guardedCoeff Last.finalCoeff
  split
  · split
    · simp only [sum_mul_sum]
      refine sum_congr rfl fun R hr => sum_congr rfl fun T ht => ?_
      obtain ⟨hr',rfl⟩ := mem_filter.mp hr
      obtain ⟨ht',rfl⟩ := mem_filter.mp ht
      exact Last.product (by omega) cut (by omega) (by omega)
        (mem_filter.mp hr').2.2 (mem_filter.mp ht').2.2 hd M
    · rfl
  · simp

def view (a : ℕ) (T : Sparse n) (M : Mask) : Table n :=
  fun C => if Last.passes a false C (mirrorMask n M)
    then T (C,mirrorMask n M) else 0

theorem view_eq (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (hu : Fast.SymmetricRows U) (M : Mask) :
    view a (run (a+1) U false a) M = atMask (run a U true a) M := by
  rw [table_eq,Last.reuse_layer (by omega) (Nat.le_succ a) (by omega) hu]
  funext C
  simp only [view,run_eq U false (Nat.le_succ a)]
  rfl

def masks (T : Sparse n) : Finset Mask := T.support.image Prod.snd

theorem masks_zero (T : Sparse n) {M : Mask} (hm : M ∉ masks T) (C : Col n) :
    T (C,M) = 0 := by
  by_contra h
  exact hm (mem_image.mpr ⟨(C,M),Finsupp.mem_support_iff.mpr h,rfl⟩)

theorem sparse_join (k : ℕ) (S V : Finset Mask) (F G : Mask → Table n)
    (hf : ∀ M ∉ V, ∀ C, F M C = 0) :
    (∑ M ∈ V ∩ S, sign M * pair k (F M) (G M)) =
      ∑ M ∈ S, sign M * pair k (F M) (G M) := by
  refine sum_subset inter_subset_right ?_
  intro M hm hn
  have h : M ∉ V := fun hv => hn (mem_inter.mpr ⟨hv,hm⟩)
  simp [pair,hf M h]

theorem odd_count (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n) :
    let T := run (a+1) U false a
    let H := run a U true a
    (∑ M ∈ masks H ∩ (center n a (a+1)).powerset, sign M *
      pair k (atMask H M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  dsimp only
  rw [sparse_join k _ _ (atMask _) (finalGroup _ _ _) (fun _ hm => masks_zero _ hm)]
  simp only [table_eq,final_eq]
  exact Last.count k U (by omega) cut (by omega) (by omega)

theorem shared_count (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (hu : Fast.SymmetricRows U) :
    let T := run (a+1) U false a
    (∑ M ∈ (masks T).image (mirrorMask n) ∩ (center n a (a+1)).powerset,
      sign M * pair k (view a T M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  dsimp only
  rw [sparse_join k _ _ (view _ _) (finalGroup _ _ _) ?_]
  · simp only [view_eq U cut hu,table_eq,final_eq]
    exact Last.count k U (by omega) cut (by omega) (by omega)
  · intro M hm C
    have h : mirrorMask n M ∉ masks (run (a+1) U false a) :=
      fun hM => hm (mem_image.mpr ⟨_,hM,mirrorMask_inv n M⟩)
    simp only [view,masks_zero _ h C,ite_self]

end

end DP622.Grouped

/-! ## Counting inverse reads and covering the next support -/

namespace DP622.Grouped
open Finset Support Join
open scoped Classical
noncomputable section

variable {n A p : ℕ}

theorem slots (n p : ℕ) (top : Bool) :
    (∑ o : Option (Fin n), (incident n top p o).powerset.card) = 4*n+1 := by
  have hh : (univ : Finset (Option (Fin n))) = insert none (univ.image some) := by
    ext o; cases o <;> simp
  rw [hh,sum_insert (by simp),sum_image (by intro a _ b _ he; exact Option.some.inj he)]
  simp [incident,through,card_powerset,Nat.mul_comm,Nat.add_comm]

theorem inverse_bound (V : Finset Mask) (X I : Mask) :
    (∑ M ∈ V, ∑ J ∈ X.powerset, if I = prior X M J then 1 else 0 : ℕ) ≤
      X.powerset.card := by
  calc
    _ = ∑ M ∈ V, ∑ O ∈ X.powerset, if M = (I \ X) ∪ O then 1 else 0 := by
      refine sum_congr rfl fun M _ => ?_
      have hc : I ∩ X ∈ X.powerset := mem_powerset.mpr inter_subset_right
      have ho : M ∩ X ∈ X.powerset := mem_powerset.mpr inter_subset_right
      rw [sum_eq_single_of_mem (I ∩ X) hc]
      · rw [sum_eq_single_of_mem (M ∩ X) ho]
        · have hs : I = prior X M (I ∩ X) ↔ M = (I \ X) ∪ (M ∩ X) := by
            have hh := step_iff (I := I) (M := M) (O := M ∩ X) (mem_powerset.mp hc)
            simpa only [Step,inter_subset_right,true_and,and_true] using hh.symm
          simp only [hs]
        · intro O hO hne
          apply if_neg
          intro h
          exact hne ((step_iff (mem_powerset.mp hc)).mp
            ⟨⟨mem_powerset.mp hO,h⟩,rfl⟩).2
      · intro J hJ hne
        apply if_neg
        intro h
        exact hne ((step_iff (I := I) (M := M) (O := M ∩ X)
          (mem_powerset.mp hJ)).mpr ⟨h,rfl⟩).2.symm
    _ ≤ ∑ _ ∈ X.powerset, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun O _ => ?_
      rw [sum_ite_eq']
      split <;> decide
    _ = _ := by simp

theorem read_bound (V : Finset Mask) (I : Mask) (n p : ℕ) (top : Bool) :
    (∑ M ∈ V, ∑ o : Option (Fin n), ∑ J ∈ (incident n top p o).powerset,
      if I = prior (incident n top p o) M J then 1 else 0 : ℕ) ≤ 4*n+1 := by
  rw [sum_comm,← slots n p top]
  exact sum_le_sum fun o _ => inverse_bound _ _ _

def candidates (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) (T : Sparse n) : Finset Mask :=
  (masks T).biUnion fun I =>
    (univ.filter fun o => eligible U top p ∅ o).biUnion fun o =>
      let X := incident n top p o
      (X.powerset.image fun O => (I \ X) ∪ O).filter fun M => M ⊆ live n top (p+1)

theorem candidates_cover (U : ℤ → Fin n → Prop) (top : Bool) (hp : p < A) :
    masks (run A U top (p+1)) ⊆ candidates U top p (run A U top p) := by
  intro M hm
  obtain ⟨⟨D,M⟩,hd,rfl⟩ := mem_image.mp hm
  have hn := Finsupp.mem_support_iff.mp hd
  change atMask (run A U top (p+1)) M D ≠ 0 at hn
  rw [← query_step U top hp M,query] at hn
  obtain ⟨o,_,ho⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨J,hJ,hj⟩ := exists_ne_zero_of_sum_ne_zero ho
  obtain ⟨C,hC,hc⟩ := exists_ne_zero_of_sum_ne_zero hj
  let X := incident n top p o
  let I := prior X M J
  have hs : I ∈ masks (run A U top p) :=
    mem_image.mpr ⟨(C,I),Finsupp.mem_support_iff.mpr ((mem_bucket _ _ _).mp hC),rfl⟩
  have hk : eligible U top p C o ∧ addCol C o = D ∧ keep A (p+1) top D M :=
    Classical.byContradiction fun h => hc (if_neg h)
  have he : eligible U top p ∅ o := by
    have := hk.1
    cases o <;> simp_all only [eligible,notMem_empty,not_false_eq_true,and_true]
  have hstep := (step_iff (X:=X) (I:=I) (M:=M) (O:=M ∩ X) (mem_powerset.mp hJ)).mpr
    ⟨rfl,rfl⟩
  exact mem_biUnion.mpr ⟨I,hs,mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,he⟩,
    mem_filter.mpr ⟨mem_image.mpr ⟨M ∩ X,mem_powerset.mpr hstep.1.1,hstep.1.2.symm⟩,
      hk.2.2.2.2⟩⟩⟩

end

end DP622.Grouped

/-! ## Scaling the weights to integers -/

namespace DP622.Scaled

def z : ℤ := 1155^2 + 1614^2

def w (n i : ℕ) : ℤ :=
  max 0 ((max 0 (20460 * (n : ℤ) - 20000 * (i : ℤ)))^2 - z * (n : ℤ)^2)

def h (n i : ℕ) : ℤ :=
  2 * max 0 ((20000 * (i : ℤ) + 10000 - 10000 * (n : ℤ))^2 - (1155 * (n : ℤ))^2)

def g (n i : ℕ) : ℤ :=
  2 * max 0 ((max 0 (10460 * (n : ℤ) - 20000 * ((i : ℤ)+1) + 10000))^2 -
    (1614 * (n : ℤ))^2)

def diag (n i : ℕ) : ℤ :=
  max 0 (z * (n : ℤ)^2 - (20000 * (i : ℤ) - 20460 * (n : ℤ))^2)

def E (n j : ℕ) : ℤ :=
  (z - 460^2) * (n : ℤ)^2 * j + 460 * 20000 * (n : ℤ) * (j : ℤ)^2

noncomputable def scale (n : ℕ) : ℝ := (20000 * (n : ℝ))^2 / Weights.α

variable {n : ℕ}

theorem scale_pos (hn : 0 < n) : 0 < scale n := by
  unfold scale Weights.α
  positivity

private theorem alpha_mul (n : ℕ) (x : ℝ) :
    scale n * (Weights.α * x) = (20000 * (n : ℝ))^2 * x := by
  rw [scale,← mul_assoc,div_mul_cancel₀ _ (show Weights.α ≠ 0 by norm_num [Weights.α])]

private theorem twice_alpha_mul (n : ℕ) (x : ℝ) :
    scale n * (2 * Weights.α * x) = 2 * ((20000 * (n : ℝ))^2 * x) := by
  rw [mul_assoc (2 : ℝ),mul_left_comm,alpha_mul]

private theorem clip {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    t * max 0 x = max 0 (t * x) := by
  rw [mul_max_of_nonneg _ _ ht,mul_zero]

private theorem grid (hn : 0 < n) (x : ℝ) :
    20000 * (n : ℝ) * (x / n) = 20000 * x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_assoc,mul_div_cancel₀ _ hn'.ne']

private theorem grid_z (n : ℕ) :
    (20000 * (n : ℝ))^2 * Weights.z = (z : ℝ) * (n : ℝ)^2 := by
  unfold Weights.z Weights.u Weights.v z
  push_cast
  ring

theorem w_eq (hn : 0 < n) (i : ℕ) :
    (w n i : ℝ) = scale n * (Weights.W n).w i := by
  have offset : 20000 * (n : ℝ) * (Weights.b - (i : ℝ) / n) =
      20460 * (n : ℝ) - 20000 * (i : ℝ) := by
    rw [mul_sub,grid hn,Weights.b]
    ring
  change _ = scale n * Weights.w ((i : ℝ) / n)
  rw [Weights.w,alpha_mul,clip (sq_nonneg _),mul_sub,← mul_pow,
    clip (show 0 ≤ 20000 * (n : ℝ) by positivity),offset,grid_z]
  simp [w]

theorem h_eq (hn : 0 < n) (i : ℕ) :
    (h n i : ℝ) = scale n * (Weights.W n).h i := by
  have offset : 20000 * (n : ℝ) * (((i : ℝ) + 1/2) / n - 1/2) =
      20000 * (i : ℝ) + 10000 - 10000 * (n : ℝ) := by
    rw [mul_sub,grid hn]
    ring
  have hu : 20000 * (n : ℝ) * Weights.u = 1155 * (n : ℝ) := by
    unfold Weights.u
    ring
  change _ = scale n * Weights.h (((i : ℝ) + 1/2) / n)
  rw [Weights.h,twice_alpha_mul,clip (sq_nonneg _),mul_sub,← mul_pow,← mul_pow,offset,hu]
  simp [h]

theorem g_eq (hn : 0 < n) (i : ℕ) :
    (g n i : ℝ) = scale n * (Weights.W n).g i := by
  have offset : 20000 * (n : ℝ) * (Weights.b - 1/2 - ((i : ℝ) + 1/2) / n) =
      10460 * (n : ℝ) - 20000 * ((i : ℝ)+1) + 10000 := by
    rw [mul_sub,grid hn,Weights.b]
    ring
  have hv : 20000 * (n : ℝ) * Weights.v = 1614 * (n : ℝ) := by
    unfold Weights.v
    ring
  change _ = scale n * Weights.g (((i : ℝ) + 1/2) / n)
  rw [Weights.g,twice_alpha_mul,clip (sq_nonneg _),mul_sub,← mul_pow,← mul_pow,
    clip (show 0 ≤ 20000 * (n : ℝ) by positivity),offset,hv]
  simp [g]

theorem diag_eq (hn : 0 < n) (i : ℕ) :
    (diag n i : ℝ) = scale n * Weights.a n i := by
  have offset : 20000 * (n : ℝ) * ((i : ℝ) / n - Weights.b) =
      20000 * (i : ℝ) - 20460 * (n : ℝ) := by
    rw [mul_sub,grid hn,Weights.b]
    ring
  rw [Weights.a,Weights.diag,alpha_mul,clip (sq_nonneg _),mul_sub,← mul_pow,grid_z,offset]
  simp [diag]

private theorem E_step (hn : 0 < n) (j : ℕ) :
    (E n (j+1) : ℝ) = (E n j : ℝ) + scale n * (Weights.W n).e j := by
  have offset : 20000 * (n : ℝ) * (Weights.b - 1) = 460 * (n : ℝ) := by
    unfold Weights.b
    ring
  have split (t x y : ℝ) : t^2 * (2 * x * y) = 2 * (t * x) * (t * y) := by ring
  change _ = _ + scale n * Weights.e (((j : ℝ) + 1/2) / n)
  rw [Weights.e,alpha_mul,mul_add,split,grid hn,mul_sub,grid_z,← mul_pow,offset]
  unfold E
  push_cast
  ring

theorem E_eq (hn : 0 < n) (j : ℕ) :
    (E n j : ℝ) = scale n * Heritage.total (Weights.W n).e j := by
  induction j with
  | zero => simp [E,Heritage.total]
  | succ j ih =>
    rw [E_step hn,ih,Heritage.total,Heritage.total,Finset.sum_range_succ,mul_add]

end DP622.Scaled

/-! ## Integer tests and counting the admissible sets of cells -/

namespace DP622.Scaled
open Finset Support Heritage Join Movement Grouped
open scoped Classical
noncomputable section

variable {n a b p A : ℕ}

def cols (n : ℕ) (C : Finset ℕ) : ℤ := ∑ i ∈ C, h n i
def G (n p : ℕ) : ℤ := ∑ i ∈ range p, g n i
def D (n : ℕ) : ℤ := 2 * ∑ i ∈ labels n, diag n i
def past (n : ℕ) (L : Finset ℕ) : ℤ := ∑ i ∈ L, w n i
def future (n j : ℕ) (L : Finset ℕ) : ℤ := ∑ i ∈ L, w n (n-i+j)

def condition (n A p : ℕ) (C L R : Finset ℕ) : Prop :=
  (∀ j ≤ p, future n j L + future n j R ≤
    cols n (range n) - cols n C + D n + G n (n-p+j) - G n j + E n (A-p+j) - E n j) ∧
  Calendar.feasible n (n-p) C L ∧ Calendar.feasible n (n-p) (reflect n C) R ∧
  past n L + past n R ≤ cols n C + G n p + D n

private theorem eq_cols (hn : 0 < n) (C : Finset ℕ) :
    (cols n C : ℝ) = scale n * ∑ i ∈ C, (Weights.W n).h i := by
  simp only [cols,Int.cast_sum,h_eq hn,mul_sum]

private theorem eq_G (hn : 0 < n) (p : ℕ) :
    (G n p : ℝ) = scale n * total (Weights.W n).g p := by
  simp only [G,Int.cast_sum,g_eq hn,mul_sum,total]

private theorem eq_D (hn : 0 < n) :
    (D n : ℝ) = scale n * diagBudget n (Weights.a n) := by
  simp only [D,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,diag_eq hn,diagBudget,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem eq_past (hn : 0 < n) (L : Finset ℕ) :
    (past n L : ℝ) = scale n * ∑ i ∈ L, (Weights.W n).w i := by
  simp only [past,Int.cast_sum,w_eq hn,mul_sum]

private theorem eq_future (hn : 0 < n) (j : ℕ) (L : Finset ℕ) :
    (future n j L : ℝ) = scale n * bill n j (Weights.W n).w L := by
  simp only [future,Int.cast_sum,w_eq hn,mul_sum,bill]

theorem condition_iff (hn : 0 < n) (A p : ℕ) (C L R : Finset ℕ) :
    condition n A p C L R ↔
      let W := Weights.W n
      let B := diagBudget n (Weights.a n)
      let k : Key := ⟨L,R,∑ i ∈ C, W.h i⟩
      Domain n A p W B C k ∧ P p W B k := by
  simp only [condition,Calendar.correct,Domain,S,P,charge,budget,and_assoc]
  refine and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ => ?_)
  · refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [← Int.cast_le (R := ℝ)]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (scale_pos hn)]
    simp only [Int.cast_add,Int.cast_sub,eq_future hn,eq_cols hn,eq_G hn,eq_D hn,E_eq hn,
        mul_add,mul_sub,total]
    apply Iff.of_eq
    congr 1
    ring
  · rw [← Int.cast_le (R := ℝ)]
    simp only [Int.cast_add,eq_past hn,eq_cols hn,eq_G hn,eq_D hn,← mul_add]
    exact mul_le_mul_iff_right₀ (scale_pos hn)

def allowedZ (A p : ℕ) (top : Bool) (C : Col n) (M : Mask) : Prop :=
  condition n A p (C.image Fin.val) (side n top p true M) (side n top p false M)

theorem keep_eq (hn : 0 < n) (A p : ℕ) (top : Bool) (C : Col n) (M : Mask) :
    keep A p top C M ↔ allowedZ A p top C M ∧ M ⊆ live n top p := by
  simp only [allowedZ,condition_iff hn,keep,Composed.key,and_assoc]

theorem passes_eq (hn : 0 < n) (a : ℕ) (top : Bool) (C : Col n) (M : Mask) :
    Last.passes a top C M ↔ allowedZ a a top C M := by
  simp only [allowedZ,condition_iff hn,Last.passes,Composed.key]

def emitZ (A p : ℕ) (U : ℤ → Fin n → Prop) (top : Bool)
    (x : Col n × Mask) : List ((Col n × Mask) × ℤ) :=
  (univ : Finset (Option (Fin n))).toList.flatMap fun o =>
    let X := incident n top p o
    let V := addCol x.1 o
    (X.powerset.filter fun O => eligible U top p x.1 o ∧
        allowedZ A (p+1) top V ((x.2 \ X) ∪ O) ∧ ((x.2 \ X) ∪ O) ⊆ live n top (p+1)).toList.map
      fun O => ((V,(x.2 \ X) ∪ O),sign (x.2 ∩ X))

def runZ (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) : ℕ → Sparse n
  | 0 => Finsupp.single (∅,∅) 1
  | p+1 => distribute (runZ A U top p) (emitZ A p U top)

theorem runZ_eq (hn : 0 < n) (A : ℕ) (U : ℤ → Fin n → Prop) (top : Bool) (p : ℕ) :
    runZ A U top p = Grouped.run A U top p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he : emitZ A p U top = emit A p U top := by
      funext x
      simp only [emitZ,emit,keep_eq hn]
    rw [runZ,Grouped.run,ih,he]

theorem countZ (k : ℕ) (U : ℤ → Fin n → Prop) (hn : 0 < n)
    (cut : a+b = n) (ha : a ≤ (n+1)/2) (hb : b ≤ (n+1)/2) :
    (∑ M ∈ (center n a b).powerset, sign M *
      pair k (atMask (runZ a U true a) M) (atMask (runZ b U false b) M)) =
      ((Cells.placements U k).card : ℤ) := by
  simp only [runZ_eq hn]
  exact Grouped.count k U cut ha hb

theorem query_stepZ (hn : 0 < n) (U : ℤ → Fin n → Prop) (top : Bool)
    (hp : p < A) (M : Mask) :
    query U top p (fun C N => allowedZ A (p+1) top C N ∧ N ⊆ live n top (p+1))
        (runZ A U top p) M =
      atMask (runZ A U top (p+1)) M := by
  have he : keep A (p+1) top = fun (C : Col n) N =>
      allowedZ A (p+1) top C N ∧ N ⊆ live n top (p+1) := by
    funext C N
    exact propext (keep_eq hn _ _ _ _ _)
  rw [runZ_eq hn,runZ_eq hn,← he,query_step U top hp M]

theorem oddZ (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n) :
    let T := runZ (a+1) U false a
    let H := runZ a U true a
    (∑ M ∈ masks H ∩ (center n a (a+1)).powerset, Support.sign M *
      pair k (atMask H M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  have hn : 0 < n := by omega
  simpa only [runZ_eq hn] using Grouped.odd_count k U cut

def viewZ (a : ℕ) (T : Sparse n) (M : Mask) : Table n :=
  fun C => if allowedZ a a false C (mirrorMask n M)
    then T (C,mirrorMask n M) else 0

theorem sharedZ (k : ℕ) (U : ℤ → Fin n → Prop) (cut : a + (a+1) = n)
    (hu : Fast.SymmetricRows U) :
    let T := runZ (a+1) U false a
    (∑ M ∈ (masks T).image (mirrorMask n) ∩ (center n a (a+1)).powerset,
      sign M * pair k (viewZ a T M) (finalGroup a U T M)) =
      ((Cells.placements U k).card : ℤ) := by
  have hn : 0 < n := by omega
  have hv : ∀ T : Sparse n, viewZ a T = view a T := by
    intro T
    funext M C
    simp only [viewZ,view,passes_eq hn]
  simpa only [runZ_eq hn,hv] using Grouped.shared_count k U cut hu

end

end DP622.Scaled
