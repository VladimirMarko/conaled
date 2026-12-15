import Examples.ScopeLibrary
import SquareKit.RelationComposition

/-! Two surjective maps transfer open programs. Their composite need not
satisfy the local hypothesis on arbitrary functions passed to a binder. -/
namespace ScopedTransfer
open Relational SquareKit.Author

variable {S : Binding} {A B C V : Type}

def square {R : A → B → Prop} {a : ActionOn S A} {b : ActionOn S B}
    (h : ∀ s, Compatible S A B R a b s) (t : Raw S V) :
    RelSquare ⟨V → A, V → B, fun x y => ∀ i, R (x i) (y i)⟩ ⟨A,B,R⟩ where
  impl x := meaningOf S A a V x t
  spec y := meaningOf S B b V y t
  preserves e := transfer S A B R a b h V _ _ e t

/-- Compose at the program with an actual intermediate assignment.
No factorization of arbitrary child functions is needed. -/
theorem through {R : A → B → Prop} {T : B → C → Prop}
    {a : ActionOn S A} {b : ActionOn S B} {c : ActionOn S C}
    (h : ∀ s, Compatible S A B R a b s) (k : ∀ s, Compatible S B C T b c s)
    (t : Raw S V) (x : V → A) (y : V → B) (z : V → C)
    (l : ∀ i, R (x i) (y i)) (r : ∀ i, T (y i) (z i)) :
    CompRel R T (meaningOf S A a V x t) (meaningOf S C c V z t) :=
  (existentialSquare (square h t) (square k t) (fun _ => rfl)).preserves
    (r := x) (s := z) ⟨y,l,r⟩

end ScopedTransfer

namespace VariantCheck
open SquareKit.Author

inductive Symbol where
  | inspectBoth
  | change

def sig := bindingSignature Symbol (fun _ => 1) fun
  | .inspectBoth, _ => 1
  | .change, _ => 0

def grade (i : Fin 4) : Fin 3 := if i < 2 then 0 else if i = 2 then 1 else 2
def alarm (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
def report := alarm ∘ grade

def actions {A : Type} (test : (A → A) → A) (u : A → A) : ActionOn sig A
  | .inspectBoth, p => test (fun x => p (0 : Fin 1) (fun _ => x))
  | .change, p => u (p (0 : Fin 1) Fin.elim0)

def inspectBoth (f : Fin 4 → Fin 4) := if grade (f 0) = grade (f 1) then f 0 else 3
def sample {n : Nat} (f : Fin (n+1) → Fin (n+1)) := f 0

def Graph (f : A → B) (x : A) (y : B) := f x = y

theorem compatible {A B : Type} {f : A → B} {a : (A → A) → A} {b : (B → B) → B}
    {u : A → A} {v : B → B}
    (ht : ∀ x y, (∀ i, f (x i) = y (f i)) → f (a x) = b y)
    (hc : ∀ i, f (u i) = v (f i)) :
    ∀ s, Compatible sig _ _ (Graph f) (actions a u) (actions b v) s := by
  intro s
  change Symbol at s
  cases s with
  | inspectBoth =>
    intro p q h
    exact ht (fun x => p (0 : Fin 1) (fun _ => x)) (fun y => q (0 : Fin 1) (fun _ => y))
      (fun i => h (0 : Fin 1) (fun _ => i) (fun _ => f i) (fun _ => rfl))
  | change =>
    intro p q h
    exact (hc _).trans (congrArg v (h (0 : Fin 1) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)))

theorem graded {u w} (h : ∀ i, grade (u i) = w (grade i)) :
    ∀ s, Compatible sig _ _ (Graph grade) (actions inspectBoth u) (actions sample w) s := by
  apply compatible _ h
  intro x y e
  unfold inspectBoth
  rw [ite_eq_left ((e 0).trans (e 1).symm)]
  exact e 0

theorem reported {w v} (h : ∀ i, alarm (w i) = v (alarm i)) :
    ∀ s, Compatible sig _ _ (Graph alarm) (actions sample w) (actions sample v) s :=
  compatible (fun _ _ e => e 0) h

def alter (i : Fin 4) : Fin 4 := if i = 1 then 2 else i

theorem failure (u v) :
    ¬ Compatible sig _ _ (Graph report) (actions inspectBoth u) (actions sample v) Symbol.inspectBoth := by
  intro h
  have ok : ∀ i, report (alter i) = report i := by decide
  have clash := h (fun _ x => alter (x (0 : Fin 1))) (fun _ y => y (0 : Fin 1))
    (fun _ x y e => (ok _).trans (e (0 : Fin 1)))
  exact absurd (show (1 : Fin 2) = 0 from clash) (by decide)

def Agrees (u : Fin 4 → Fin 4) (v : Fin 2 → Fin 2) :=
  ∀ (V : Type) (env : V → Fin 4) (t : Raw sig V),
    report (meaningOf sig _ (actions inspectBoth u) V env t) =
      meaningOf sig _ (actions sample v) V (report ∘ env) t

theorem via {u : Fin 4 → Fin 4} {w : Fin 3 → Fin 3} {v : Fin 2 → Fin 2}
    (g : ∀ i, grade (u i) = w (grade i)) (a : ∀ i, alarm (w i) = v (alarm i)) :
    Agrees u v := by
  intro V env t
  obtain ⟨_,first,second⟩ := ScopedTransfer.through (graded g) (reported a) t env
    (grade ∘ env) (report ∘ env) (fun _ => rfl) (fun _ => rfl)
  exact (congrArg alarm first).trans second

def witness : Raw sig Empty :=
  .app Symbol.inspectBoth fun _ =>
    .app Symbol.change fun _ => .var (.inr (.inl (0 : Fin 1)))

def representative (i : Fin 3) : Fin 4 := if i = 0 then 0 else if i = 1 then 2 else 3

private theorem grade_representative : ∀ i, grade (representative i) = i := by decide

theorem criterion (u : Fin 4 → Fin 4) (v : Fin 2 → Fin 2)
    (h : ∀ i, report (u i) = v (report i)) :
    Agrees u v ↔ grade (u 0) = grade (u 1) := by
  constructor
  · intro ok
    have eq : report (inspectBoth u) = v 0 := ok Empty Empty.elim witness
    by_contra ne
    rw [inspectBoth,ite_eq_right ne] at eq
    have first : report (u 0) = 1 := (h 0).trans eq.symm
    have second : report (u 1) = 1 := (h 1).trans eq.symm
    have only : ∀ i, report i = 1 → grade i = 2 := by decide
    exact ne ((only _ first).trans (only _ second).symm)
  · intro same
    let w := grade ∘ u ∘ representative
    apply via (w := w)
    · intro i
      have split : ∀ i, representative (grade i) = i ∨ i = 1 := by decide
      rcases split i with eq|rfl
      · exact congrArg (grade ∘ u) eq.symm
      · exact same.symm
    · intro i
      exact (h (representative i)).trans (congrArg (v ∘ alarm) (grade_representative i))

/-- A single open use tests the alarm condition, and inspection tests the
two representatives in the first grade. -/
theorem agrees_iff (u : Fin 4 → Fin 4) (v : Fin 2 → Fin 2) :
    Agrees u v ↔ (∀ i, report (u i) = v (report i)) ∧ grade (u 0) = grade (u 1) := by
  constructor
  · intro ok
    have step (i : Fin 4) : report (u i) = v (report i) :=
      ok Unit (fun _ => i) (.app Symbol.change (fun _ => .var (.inr ())))
    exact ⟨step, (criterion u v step).mp ok⟩
  · rintro ⟨step,same⟩
    exact (criterion u v step).mpr same

theorem grade_onto : Function.Surjective grade := by
  exact fun i => ⟨_,grade_representative i⟩

theorem alarm_onto : Function.Surjective alarm := by
  intro i
  exact ⟨if i = 0 then 0 else 2, (show ∀ j : Fin 2, alarm (if j = 0 then 0 else 2) = j by decide) i⟩

theorem all_terms : Agrees id id := via (w := id) (fun _ => rfl) (fun _ => rfl)

def swap (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else i

theorem swap_agrees : Agrees swap id :=
  (agrees_iff swap id).mpr ⟨by decide,rfl⟩

theorem alter_fails : ¬ Agrees alter id :=
  mt (criterion alter id (by decide)).mp (by decide)

/-- Without a nontrivial unary operation each term is zero or a projection.
The choice is uniform in the assignment. -/
theorem zero_or_var {V : Type} (t : Raw sig V) :
    (∀ ρ, meaningOf sig _ (actions inspectBoth id) V ρ t = 0) ∨
    ∃ v, ∀ ρ, meaningOf sig _ (actions inspectBoth id) V ρ t = ρ v := by
  induction t with
  | var v => exact .inr ⟨v,fun _ => rfl⟩
  | app s xs ih =>
    change Symbol at s
    cases s with
    | change =>
      rcases ih (0 : Fin 1) with h|⟨i,h⟩
      · exact .inl fun ρ => h (Sum.elim Fin.elim0 ρ)
      · rcases i with i|v
        · exact Fin.elim0 i
        · exact .inr ⟨v, fun ρ => h (Sum.elim Fin.elim0 ρ)⟩
    | inspectBoth =>
      have step (ρ) : meaningOf sig _ (actions inspectBoth id) _ ρ (.app Symbol.inspectBoth xs) =
          inspectBoth (fun x => meaningOf sig _ (actions inspectBoth id) _
            (Sum.elim (fun _ => x) ρ) (xs (0 : Fin 1))) := rfl
      rcases ih (0 : Fin 1) with h|⟨i,h⟩
      · left
        intro ρ
        rw [step]
        simp only [h]
        rfl
      · rcases i with i|v
        · left
          intro ρ
          rw [step]
          simp only [h]
          rfl
        · exact .inr ⟨v,fun ρ => by simp [step,h,inspectBoth]⟩

/-- Vary one bound input with the surrounding environment fixed. Allow
the author to supply one free variable for an arbitrary constant. -/
theorem body_iff (f : Fin 4 → Fin 4) :
    (∃ (t : Raw sig (Fin 1 ⊕ Unit)) (c : Fin 4), ∀ x,
      meaningOf sig _ (actions inspectBoth id) _ (Sum.elim (fun _ => x) (fun _ => c)) t = f x) ↔
    f = id ∨ ∃ c, f = fun _ => c := by
  constructor
  · rintro ⟨t,c,h⟩
    rcases zero_or_var t with z|⟨i,k⟩
    · exact .inr ⟨0,funext fun x => (h x).symm.trans (z _)⟩
    · rcases i with i|i
      · exact .inl (funext fun x => (h x).symm.trans (k _))
      · exact .inr ⟨c,funext fun x => (h x).symm.trans (k _)⟩
  · rintro (rfl|⟨c,rfl⟩)
    · exact ⟨.var (.inl 0),0,fun _ => rfl⟩
    · exact ⟨.var (.inr ()),c,fun _ => rfl⟩

end VariantCheck
