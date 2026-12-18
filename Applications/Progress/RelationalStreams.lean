import Applications.Progress.SpineObservations
import SquareKit.RelationalRefinement

/-! A silent transition can spend potential or match a silent transition.
Emissions must match in order and pay for the continuation. -/
namespace Progress
open PartialLoop.RelRefinement

variable {S T U A B C : Type} {f : Producer T A} {g : Producer S B}
  {d : Producer U C} {R : T → S → Nat → Prop} {V : A → B → Prop}
  {P : U → T → Nat → Prop} {W : C → A → Prop} {k l p : Nat} {t : T} {s : S}

inductive Pulse (R : T → S → Nat → Prop) (V : A → B → Prop) (k p : Nat) (s : S) :
    (A × T) ⊕ T → (B × S) ⊕ S → Prop where
  | wait {u q z} : R u s q → 1 + q ≤ p → Pulse R V k p s (.inr u) z
  | skip {u v q} : R u v q → 1 + q ≤ p + k → Pulse R V k p s (.inr u) (.inr v)
  | emit {a b u v q} : V a b → R u v q → 1 + q ≤ p + k →
      Pulse R V k p s (.inl (a,u)) (.inl (b,v))

def StreamRefinement (f : Producer T A) (g : Producer S B) (R : T → S → Nat → Prop)
    (V : A → B → Prop) (k : Nat) : Prop :=
  ∀ ⦃t s p⦄, R t s p → Pulse R V k p s (f t) (g s)

namespace StreamRefinement

theorem comp (outer : StreamRefinement d f P W l) (inner : StreamRefinement f g R V k) :
    StreamRefinement d g (Via P R l) (fun c b => ∃ a, W c a ∧ V a b) (l*k) := by
  rintro u s _ ⟨t,q,r,hq,hr,rfl⟩
  have o := outer hq
  have i := inner hr
  generalize d u = x at o ⊢
  generalize f t = y at o i
  generalize g s = z at i ⊢
  cases o with
  | wait h cost => exact .wait ⟨_,_,_,h,hr,rfl⟩ (by omega)
  | skip h cost =>
    cases i with
    | wait j bound =>
      have := Nat.mul_le_mul_left l bound
      rw [Nat.mul_add, Nat.mul_one] at this
      exact .wait ⟨_,_,_,h,j,rfl⟩ (by omega)
    | skip j bound =>
      have := Nat.mul_le_mul_left l bound
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
      exact .skip ⟨_,_,_,h,j,rfl⟩ (by omega)
  | emit w h cost =>
    cases i with
    | emit v j bound =>
      have := Nat.mul_le_mul_left l bound
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
      exact .emit ⟨_,w,v⟩ ⟨_,_,_,h,j,rfl⟩ (by omega)

/-- Project a first emission, retaining its exact logical cost. -/
theorem project (h : StreamRefinement f g R V k) (start : R t s p)
    {x : A × T} {n : Nat} (e : Evaluates f t x n) :
    ∃ y m q, Evaluates g s y m ∧ V x.1 y.1 ∧ R x.2 y.2 q ∧ m ≤ n ∧ n + q ≤ p + k*m := by
  induction e generalizing s p with
  | done eq =>
    have step := h start
    rw [eq] at step
    generalize he : g s = z at step
    cases step with
    | emit v j cost => exact ⟨_,1,_,.done he,v,j,le_rfl,by simpa using cost⟩
  | next eq _ ih =>
    have step := h start
    rw [eq] at step
    generalize he : g s = z at step
    cases step with
    | wait j cost =>
      obtain ⟨y,m,q,a,b,c,d,e⟩ := ih j
      exact ⟨y,m,q,a,b,c,by omega,by omega⟩
    | skip j cost =>
      obtain ⟨y,m,q,a,b,c,d,e⟩ := ih j
      exact ⟨y,m+1,q,.next he a,b,c,by omega,by rw [Nat.mul_succ]; omega⟩

/-- Logical delivery forces physical delivery. Every unmatched step
strictly decreases the remaining budget. -/
theorem realize (h : StreamRefinement f g R V k) (start : R t s p)
    {y : B × S} {m : Nat} (e : Evaluates g s y m) :
    ∃ x n q, Evaluates f t x n ∧ V x.1 y.1 ∧ R x.2 y.2 q ∧ m ≤ n ∧ n + q ≤ p + k*m := by
  generalize fuel : p + k*m = budget
  induction budget using Nat.strong_induction_on generalizing t s m p with
  | h budget ih =>
    have step := h start
    generalize hf : f t = z at step
    generalize hg : g s = w at step
    cases step with
    | wait j cost =>
      obtain ⟨x,n,q,a,b,c,d,e'⟩ := ih _ (by omega) j e rfl
      exact ⟨x,n+1,q,.next hf a,b,c,by omega,by omega⟩
    | skip j cost =>
      cases e with
      | done eq => rw [hg] at eq; contradiction
      | next eq rest =>
        rw [hg] at eq
        cases eq
        rw [Nat.mul_succ] at fuel
        obtain ⟨x,n,q,a,b,c,d,e'⟩ := ih _ (by omega) j rest rfl
        exact ⟨x,n+1,q,.next hf a,b,c,by omega,by omega⟩
    | emit v j cost =>
      cases e with
      | done eq =>
        rw [hg] at eq
        cases eq
        exact ⟨_,1,_,.done hf,v,j,le_rfl,by omega⟩
      | next eq => rw [hg] at eq; contradiction

theorem project_prefix (h : StreamRefinement f g R V k) (start : R t s p)
    {xs : List A} {u n} (e : Delivers f t xs u n) :
    ∃ ys v m q, Delivers g s ys v m ∧ List.Forall₂ V xs ys ∧ R u v q ∧
      m ≤ n ∧ n + q ≤ p + k*m := by
  induction e generalizing s p with
  | nil => exact ⟨[],_,0,_,.nil _,.nil,start,le_rfl,by simp⟩
  | cons first _ ih =>
    obtain ⟨⟨b,v⟩,i,r,hb,hv,hr,le,cost⟩ := h.project start first
    obtain ⟨ys,w,m,q,hy,vs,hq,bound,rest⟩ := ih hr
    exact ⟨b::ys,w,i+m,q,.cons hb hy,.cons hv vs,hq,Nat.add_le_add le bound,
      by rw [Nat.mul_add]; omega⟩

theorem realize_prefix (h : StreamRefinement f g R V k) (start : R t s p)
    {ys : List B} {v m} (e : Delivers g s ys v m) :
    ∃ xs u n q, Delivers f t xs u n ∧ List.Forall₂ V xs ys ∧ R u v q ∧
      m ≤ n ∧ n + q ≤ p + k*m := by
  induction e generalizing t p with
  | nil => exact ⟨[],_,0,_,.nil _,.nil,start,le_rfl,by simp⟩
  | cons first _ ih =>
    obtain ⟨⟨a,u⟩,i,r,ha,hv,hr,le,cost⟩ := h.realize start first
    obtain ⟨xs,w,n,q,hx,vs,hq,bound,rest⟩ := ih hr
    exact ⟨a::xs,w,i+n,q,.cons ha hx,.cons hv vs,hq,Nat.add_le_add le bound,
      by rw [Nat.mul_add]; omega⟩

theorem productive_iff (h : StreamRefinement f g R V k) (start : R t s p) :
    Productive f t ↔ Productive g s := by
  constructor
  · intro prod n
    obtain ⟨xs,u,i,len,e⟩ := prod n
    obtain ⟨ys,v,m,_,d,vs,_⟩ := h.project_prefix start e
    exact ⟨ys,v,m,vs.length_eq.symm.trans len,d⟩
  · intro prod n
    obtain ⟨ys,v,m,len,e⟩ := prod n
    obtain ⟨xs,u,i,_,d,vs,_⟩ := h.realize_prefix start e
    exact ⟨xs,u,i,vs.length_eq.trans len,d⟩

open SquareKit PartialSpine SpineObservations

/-- Two-sided coverage of open prefixes. Producers have no completed end. -/
def Related (V : A → B → Prop) (I : Observations A) (J : Observations B) : Prop :=
  (∀ xs, openPrefix xs ∈ I → ∃ ys, openPrefix ys ∈ J ∧ List.Forall₂ V xs ys) ∧
  (∀ ys, openPrefix ys ∈ J → ∃ xs, openPrefix xs ∈ I ∧ List.Forall₂ V xs ys)

theorem meanings (h : StreamRefinement f g R V k) (start : R t s p) :
    Related V (observations f t) (observations g s) := by
  constructor
  · intro xs hx
    obtain ⟨_,_,e⟩ := (openPrefix_mem_iff _ _ _).mp hx
    obtain ⟨ys,_,_,_,d,vs,_⟩ := h.project_prefix start e
    exact ⟨ys,(openPrefix_mem_iff _ _ _).mpr ⟨_,_,d⟩,vs⟩
  · intro ys hy
    obtain ⟨_,_,e⟩ := (openPrefix_mem_iff _ _ _).mp hy
    obtain ⟨xs,_,_,_,d,vs,_⟩ := h.realize_prefix start e
    exact ⟨xs,(openPrefix_mem_iff _ _ _).mpr ⟨_,_,d⟩,vs⟩

/-- An instrumented compiled cursor keeps emitted values newest first.
The log is proof instrumentation, not a storage claim about a fused producer. -/
def record (f : Producer T A) : PartialLoop.Body (T × List A) Empty (T × List A) :=
  .jump fun (t,xs) => match f t with
    | .inl (a,u) => (u,a::xs)
    | .inr u => (u,xs)

private theorem first_record {x : A × T} {n : Nat} (e : Evaluates f t x n)
    (xs : List A) :
    PartialLoop.run (record f) n (.inr (t,xs)) = .inr (x.2,x.1::xs) := by
  induction e with
  | done eq =>
    rw [PartialLoop.tick _ 0]
    simp [record, PartialLoop.denote, eq, PartialLoop.run]
  | next eq _ ih =>
    rw [PartialLoop.tick]
    simpa only [record, PartialLoop.denote, eq] using ih

theorem record_delivery {xs : List A} {u : T} {n : Nat} (e : Delivers f t xs u n)
    (log : List A) :
    PartialLoop.run (record f) n (.inr (t,log)) = .inr (u,xs.reverse ++ log) := by
  induction e generalizing log with
  | nil => rfl
  | cons first _ ih =>
    have add (i j : Nat) (z : Empty ⊕ (T × List A)) :
        PartialLoop.run (record f) (i+j) z =
          PartialLoop.run (record f) j (PartialLoop.run (record f) i z) := by
      rw [Nat.add_comm]
      exact Function.iterate_add_apply _ _ _ _
    rw [add, first_record first, ih]
    simp

def Logged (R : T → S → Nat → Prop) (V : A → B → Prop)
    (u : T × List A) (v : S × List B) (p : Nat) : Prop :=
  R u.1 v.1 p ∧ List.Forall₂ V u.2 v.2

theorem compiled (h : StreamRefinement f g R V k) :
    PartialLoop.RelRefinement (record f) (record g) (Logged R V) k := by
  apply of_step
  rintro ⟨t,xs⟩ ⟨s,ys⟩ p ⟨start,vs⟩
  have link := h start
  dsimp only at link
  simp only [record, PartialLoop.denote]
  generalize hf : f t = x at link ⊢
  generalize hg : g s = y at link
  cases link with
  | wait j cost => exact ⟨0,by decide,_,⟨j,vs⟩,by simpa using cost⟩
  | skip j cost =>
    refine ⟨1,le_rfl,?_⟩
    rw [PartialLoop.tick _ 0]
    simp only [PartialLoop.denote, hg]
    exact ⟨_,⟨j,vs⟩,by simpa using cost⟩
  | emit v j cost =>
    refine ⟨1,le_rfl,?_⟩
    rw [PartialLoop.tick _ 0]
    simp only [PartialLoop.denote, hg]
    exact ⟨_,⟨j,.cons v vs⟩,by simpa using cost⟩

theorem sessions (h : StreamRefinement f g R V k) (start : R t s p) (ns : List Nat) :
    ∃ ms, History (record f) (record g) (Logged R V) k (t,[]) (s,[]) p ns ms :=
  h.compiled.sessions ⟨start,.nil⟩ ns

end StreamRefinement
end Progress
