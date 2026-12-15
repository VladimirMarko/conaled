import Starter
namespace Alternative
open Starter

inductive Part where
  | head | tail

inductive Term : Type → Type 1 where
  | var {V} (name : V) : Term V
  | cat {V} (left right : Term V) : Term V
  | peel {V} (subject empty : Term V) (success : Term (Part ⊕ V)) : Term V

def meaning : {V : Type} → Term V → (V → Word) → Word
  | _, .var x, ρ => ρ x
  | _, .cat l r, ρ => meaning l ρ ++ meaning r ρ
  | _, .peel s e b, ρ =>
    match meaning s ρ with
    | [] => meaning e ρ
    | h :: t => meaning b (Sum.elim (fun | .head => [h] | .tail => t) ρ)

abbrev Prefixer := Word → Word

def push (x : Word) : Prefixer := fun z => x ++ z

def emit : {V : Type} → Term V → (V → Prefixer) → Prefixer
  | _, .var x, δ => δ x
  | _, .cat l r, δ => fun z => emit l δ (emit r δ z)
  | _, .peel s e b, δ =>
    match emit s δ [] with
    | [] => emit e δ
    | h :: t => emit b (fun
      | .inl .head => List.cons h
      | .inl .tail => push t
      | .inr x => δ x)

inductive Input where
  | x | y

def source : Term Input :=
  .peel (.var .x) (.cat (.var .y) (.var .y))
    (.peel (.var (.inl .tail)) (.cat (.var (.inr .y)) (.var (.inl .head)))
      (.cat (.var (.inl .tail))
        (.cat (.var (.inr (.inl .head)))
          (.cat (.var (.inl .head))
            (.cat (.var (.inr (.inr .y))) (.var (.inr (.inl .tail))))))))

def valuation (p : Word × Word) : Input → Word
  | .x => p.1
  | .y => p.2

def execute (p : Word × Word) := emit source (push ∘ valuation p) []

theorem emit_eq {V : Type} (a : Term V) (ρ : V → Word) (δ : V → Prefixer)
    (vars : ∀ x z, δ x z = ρ x ++ z) (z : Word) :
    emit a δ z = meaning a ρ ++ z := by
  induction a generalizing z with
  | var x => exact vars x z
  | cat l r ihl ihr =>
    simp only [emit, meaning, ihl ρ δ vars, ihr ρ δ vars, List.append_assoc]
  | peel s e b ihs ihe ihb =>
    simp only [emit, meaning, ihs ρ δ vars [], List.append_nil]
    cases meaning s ρ with
    | nil => exact ihe ρ δ vars z
    | cons h t =>
      apply ihb
      intro v y
      cases v with
      | inl slot => cases slot <;> rfl
      | inr x => exact vars x y

theorem agreement {V : Type} (a : Term V) (ρ : V → Word) :
    emit a (push ∘ ρ) [] = meaning a ρ := by
  exact (emit_eq a ρ (push ∘ ρ) (fun _ _ => rfl) []).trans (List.append_nil _)

def answer : Word × Word → Word
  | ([], y) => y ++ y
  | ([h], y) => y ++ [h]
  | (h :: k :: u, y) => u ++ (h :: k :: (y ++ (k :: u)))

theorem selected (p : Word × Word) : meaning source (valuation p) = answer p := by
  obtain ⟨x,y⟩ := p
  cases x with
  | nil => rfl
  | cons h t => cases t <;> rfl

def expected (p : Word × Word) (w : Word) := w = answer p

theorem checked (p : Word × Word) : expected p (execute p) :=
  (agreement source (valuation p)).trans (selected p)

def entry : AuthorProject.Entry (Word × Word) Word :=
  ⟨execute, expected, checked, parsePair, display⟩

theorem installed (p : Word × Word) : entry.execute p = answer p := entry.correct p

theorem first : entry.execute ([false,true],[true]) = [false,true,true,true] :=
  installed _

end Alternative
