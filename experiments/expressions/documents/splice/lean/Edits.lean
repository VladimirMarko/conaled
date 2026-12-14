import Applications.Stack.Machine

/-! A word in each of two fields. Copy selects the source field. -/
namespace DocumentEdit

inductive Field where
  | heading
  | body
  deriving DecidableEq, Repr

open Field
abbrev Word := List Bool
abbrev Page (A : Type) := A × A
abbrev Document := Page Word

variable {A B : Type}

def read (p : Page A) : Field → A
  | heading => p.1
  | body => p.2

def update (p : Page A) (i : Field) (x : A) : Page A :=
  match i with
  | heading => (x,p.2)
  | body => (p.1,x)

def stamp (snoc : A → Bool → A) (i : Field) (b : Bool) (p : Page A) :=
  update p i (snoc (read p i) b)

def copy (i : Field) (p : Page A) : Page A :=
  (read p i,read p i)

def restore (f : Page A → Page A) (p : Page A) : Page A :=
  (p.1,(f p).2)

inductive Edit where
  | skip
  | add (i : Field) (b : Bool)
  | copy (fromField : Field)
  | seq (p q : Edit)
  | scoped (p : Edit)
  | splice (p q : Edit)

def act (snoc : A → Bool → A) : Edit → Page A → Page A
  | .skip => id
  | .add i b => stamp snoc i b
  | .copy i => copy i
  | .seq p q => act snoc q ∘ act snoc p
  | .scoped p => restore (act snoc p)
  | .splice p q => fun d => ((act snoc p d).1,(act snoc q d).2)

def snoc (w : Word) (b : Bool) := w ++ [b]
def run := act snoc

theorem nested (e : Edit) : run (.scoped (.scoped e)) = run (.scoped e) := rfl

theorem append_scoped (b : Bool) : run (.scoped (.add heading b)) = run .skip := rfl

def trial : Edit := .seq (.scoped (.seq (.add heading true) (.copy heading))) (.add body false)

theorem trial_result (d : Document) : run trial d = (d.1,d.1 ++ [true,false]) := by
  change (d.1,(d.1 ++ [true]) ++ [false]) = _
  rw [List.append_assoc]
  rfl

def both (f : A → B) (p : Page A) : Page B := (f p.1,f p.2)

theorem simulate {s : A → Bool → A} {t : B → Bool → B} (f : A → B)
    (law : ∀ x b, f (s x b) = t (f x) b) (e : Edit) (p : Page A) :
    both f (act s e p) = act t e (both f p) := by
  induction e generalizing p with
  | skip => rfl
  | add i b => cases i <;> simp [act,stamp,update,both,read,law]
  | copy i => cases i <;> rfl
  | seq e g ih jh => simp only [act,Function.comp_apply,jh,ih]
  | «scoped» e ih =>
    have bodyEq := congrArg Prod.snd (ih p)
    exact Prod.ext rfl bodyEq
  | splice e g ih jh =>
    have headingEq := congrArg Prod.fst (ih p)
    have bodyEq := congrArg Prod.snd (jh p)
    exact Prod.ext headingEq bodyEq

def newTrial : Edit :=
  .splice (.seq (.copy heading) (.add heading true)) (.seq (.copy body) (.add body false))

theorem spliceRule (p q : Edit) (d : Document) :
    run (.splice p q) d = ((run p d).1,(run q d).2) := rfl

theorem newResult (d : Document) :
    run newTrial d = (d.1 ++ [true],d.2 ++ [false]) := by
  rw [newTrial,spliceRule]
  rfl

end DocumentEdit
