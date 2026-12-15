import Split
namespace Alternative
open Starter

inductive Part where
  | head | tail

inductive Side where
  | before | after

inductive Term : Type → Type 1 where
  | var {V} (name : V) : Term V
  | cat {V} (left right : Term V) : Term V
  | peel {V} (subject empty : Term V) (success : Term (Part ⊕ V)) : Term V
  | cut {V} (subject : Term V) (failure : Term (Unit ⊕ V)) (success : Term (Side ⊕ V)) : Term V

def meaning : {V : Type} → Term V → (V → Word) → Word
  | _, .var x, ρ => ρ x
  | _, .cat l r, ρ => meaning l ρ ++ meaning r ρ
  | _, .peel s e b, ρ =>
    match meaning s ρ with
    | [] => meaning e ρ
    | h :: t => meaning b (Sum.elim (fun | .head => [h] | .tail => t) ρ)
  | _, .cut s e b, ρ =>
    let w := meaning s ρ
    match split w with
    | none => meaning e (Sum.elim (fun _ => w) ρ)
    | some (a, t) => meaning b (Sum.elim (fun | .before => a | .after => t) ρ)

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
  | _, .cut s e b, δ =>
    let w := emit s δ []
    match scan w [] with
    | none => emit e (Sum.elim (fun _ => push w) δ)
    | some (a, t) => emit b (fun
      | .inl .before => push a
      | .inl .after => push t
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
  | cut s e b ihs ihe ihb =>
    simp only [emit, meaning, ihs ρ δ vars [], List.append_nil, scan_nil]
    cases split (meaning s ρ) with
    | none =>
      apply ihe
      intro v y
      cases v with
      | inl => rfl
      | inr x => exact vars x y
    | some p =>
      obtain ⟨a,t⟩ := p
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

def cutSource : Term Input :=
  .cut (.cat (.var .x) (.var .y)) (.cat (.var (.inl ())) (.var (.inr .x)))
    (.peel (.var (.inl .after)) (.cat (.var (.inl .before)) (.var (.inr .y)))
      (.cat (.var (.inl .tail))
        (.cat (.var (.inr (.inl .before)))
          (.cat (.var (.inl .head)) (.var (.inr (.inr .x)))))))

def cutExecute (p : Word × Word) := emit cutSource (push ∘ valuation p) []

def afterCut (x y a : Word) : Word → Word
  | [] => a ++ y
  | h :: t => t ++ (a ++ h :: x)

def cutAnswer (p : Word × Word) : Word :=
  match split (p.1 ++ p.2) with
  | none => (p.1 ++ p.2) ++ p.1
  | some (a,b) => afterCut p.1 p.2 a b

theorem cut_selected (p : Word × Word) : meaning cutSource (valuation p) = cutAnswer p := by
  change (match split (p.1 ++ p.2) with
    | none => (p.1 ++ p.2) ++ p.1
    | some (a,b) => match b with
      | [] => a ++ p.2
      | h :: t => t ++ (a ++ ([h] ++ p.1))) = _
  unfold cutAnswer
  cases split (p.1 ++ p.2) with
  | none => rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    cases b <;> rfl

def cutExpected (p : Word × Word) (w : Word) := w = cutAnswer p

theorem cut_checked (p : Word × Word) : cutExpected p (cutExecute p) :=
  (agreement cutSource (valuation p)).trans (cut_selected p)

def cutEntry : AuthorProject.Entry (Word × Word) Word :=
  ⟨cutExecute, cutExpected, cut_checked, parsePair, display⟩

theorem cut_installed (p : Word × Word) : cutEntry.execute p = cutAnswer p := cutEntry.correct p

theorem cut_failure (x y : Word) (h : true ∉ x ++ y) :
    cutEntry.execute (x,y) = (x ++ y) ++ x := by
  rw [cut_installed]
  simp only [cutAnswer, (split_none _).mpr h]

theorem cut_success (x y a b : Word) (h : true ∉ a) (eq : x ++ y = a ++ true :: b) :
    cutEntry.execute (x,y) = afterCut x y a b := by
  rw [cut_installed]
  simp only [cutAnswer, eq, split_first a b h]

theorem delimiter :
    cutEntry.execute ([false,true],[true,false]) = [false,false,true,false,true] :=
  cut_success _ _ [false] [true,false] (by decide) rfl

theorem no_delimiter :
    cutEntry.execute ([false],[false,false]) = [false,false,false,false] :=
  cut_failure _ _ (by decide)

end Alternative
