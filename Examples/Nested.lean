import Applications.Progress.Nested
import Applications.Progress.SequencePipeline
import SquareKit.ListFoldCompiler
import SquareKit.ProducerFusion

namespace Examples.NestedRows
open SquareKit PartialSpine Progress Progress.Sequence Order
open FirstOrderCompiler

def outer : Step (List Nat) Nat
  | [] => .inl none
  | x :: xs => .inl (some (x,xs))

/-- Opening a row needs one silent pull before the first item. -/
def inner : Step (Bool × Nat × Nat) Nat
  | (true,n,y) => .inr (false,n,y)
  | (false,0,_) => .inl none
  | (false,n+1,y) => .inl (some (y,false,n,y))

theorem outer_eq (xs : List Nat) :
    meaning outer xs = Ideal.principal (ofList xs) := by
  induction xs with
  | nil => rw [meaning_step]; rfl
  | cons x xs ih =>
    rw [meaning_step outer (x :: xs)]
    simp only [outer, ih, Observations.cons_principal]; rfl

theorem row (n y : Nat) :
    meaning inner (false,n,y) = Ideal.principal (ofList (List.replicate n y)) := by
  induction n with
  | zero => rw [meaning_step]; rfl
  | succ n ih =>
    rw [meaning_step inner (false,n+1,y)]
    simp only [inner, ih, Observations.cons_principal, List.replicate_succ]; rfl

def rows (len value : Nat → Nat) := Nested.step outer inner (fun x => (true,len x,value x))

theorem flatten (len value : Nat → Nat) (xs : List Nat) :
    meaning (rows len value) (xs,none) =
      Ideal.principal (ofList (xs.flatMap fun x => List.replicate (len x) (value x))) := by
  have h : (meaning inner ∘ (fun x => (true,len x,value x))) =
      fun x => Ideal.principal (ofList (List.replicate (len x) (value x))) := by
    funext x
    rw [Function.comp_apply, meaning_step inner (true,_,_)]
    exact row _ _
  rw [rows, Nested.square, Nested.spec, h, outer_eq]
  exact Observations.flatMap_ofList _ _

/-- For zero-or-one rows exactly the finite pure fusion contract applies. -/
theorem restricted (f : Nat → Nat) (test : Nat → Bool) (xs : List Nat) :
    meaning (rows (fun x => if test (f x) then 1 else 0) f) (xs, none) =
      Ideal.principal (ofList (ProducerFusion.fused f test (fun ys y => ys ++ [y]) [] xs).1) := by
  rw [flatten, ProducerFusion.ordered]
  have h : (xs.flatMap fun x => List.replicate (if test (f x) then 1 else 0) (f x)) =
      ProducerFusion.values f test xs := by
    unfold ProducerFusion.values
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : test (f x) <;> simp [ih, e]
  rw [h]

inductive Op : Ty → Ty → Type where
  | inc : Op .base .base

def scalar : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .inc, n => n+1

abbrev Expr := Term Op [.base] .base

def denote (t : Expr) (x : Nat) : Nat := eval scalar t ((),x)

def lower (t : Expr) (x : Nat) : Nat :=
  compile (ListFoldCompiler.functionScalar scalar) t ((),x)

theorem lower_eq (t : Expr) (x : Nat) : lower t x = denote t x :=
  compile_sound _ (ListFoldCompiler.functionScalarSound scalar) t ((),x)

inductive Control where
  | fetch (xs : List Nat)
  | wait (xs : List Nat) (count value : Nat)
  | send (xs : List Nat) (count value : Nat)
  deriving DecidableEq, Repr

def encode : List Nat × Option (Bool × Nat × Nat) → Control
  | (xs, none) => .fetch xs
  | (xs, some (true,n,y)) => .wait xs n y
  | (xs, some (false,n,y)) => .send xs n y

def emit (len value : Expr) : Step Control Nat
  | .fetch [] => .inl none
  | .fetch (x :: xs) => .inr (.wait xs (lower len x) (lower value x))
  | .wait xs n y => .inr (.send xs n y)
  | .send xs 0 _ => .inr (.fetch xs)
  | .send xs (n+1) y => .inl (some (y,.send xs n y))

theorem simulation (len value : Expr) :
    Simulates (rows (denote len) (denote value)) (emit len value) encode := by
  rintro ⟨xs,_|⟨b,n,y⟩⟩
  · cases xs <;> simp [encode, emit, lower_eq, rows, Nested.step, outer]
  · cases b <;> cases n <;> rfl

theorem generated (len value : Expr) (xs : List Nat) :
    meaning (emit len value) (.fetch xs) =
      Ideal.principal (ofList (xs.flatMap fun x =>
        List.replicate (denote len x) (denote value x))) :=
  ((simulation len value).meaning_eq (xs,none)).trans (flatten _ _ _)

theorem sessions (len value : Expr) (xs ns : List Nat) :
    session (emit len value) (.fetch xs) ns =
      Prod.map id (Option.map encode)
        ((collect (rows (denote len) (denote value)))^[ns.sum] ([],some (xs,none))) := by
  rw [← history]
  exact (simulation len value).session_eq (xs,none) ns

def arg : Expr := .var .here
def inc : Expr := .prim .inc arg

example : session (emit arg inc) (.fetch [2,1]) [0] = ([], some (.fetch [2,1])) := rfl
example : session (emit arg inc) (.fetch [2,1]) [1] = ([], some (.wait [1] 2 3)) := rfl
example : session (emit arg inc) (.fetch [2,1]) [1,1] = ([], some (.send [1] 2 3)) := rfl
example : session (emit arg inc) (.fetch [2,1]) [1,1,2,1] = ([3,3],some (.fetch [1])) := rfl
example : session (emit arg inc) (.fetch [2,1]) [1,1,2,1,5] = ([3,3,2],none) := rfl
example : session (emit inc arg) (.fetch [2,1]) [1,0,17] = ([2,2,2,1,1],none) := rfl

/-- Dropping the saved row loses its next answer. Inserting another wait
preserves the ideal but changes a one-pull observation. -/
example :
    session (emit arg inc) (.send [] 1 3) [1] = ([3],some (.send [] 0 3)) ∧
    session (emit arg inc) (.fetch []) [1] = ([],none) ∧
    session (emit arg inc) (.wait [] 1 3) [1] = ([],some (.send [] 1 3)) ∧
    meaning (emit arg inc) (.wait [] 1 3) = meaning (emit arg inc) (.send [] 1 3) :=
  ⟨rfl,rfl,rfl,silence rfl⟩

def forever : Step Nat Nat := fun n => .inl (some (n,n+1))

theorem first_only (x : Nat) (xs : List Nat) :
    meaning (Nested.step outer forever id) (x :: xs,none) =
      stream (Stream'.corec' (fun n : Nat => (n,n+1)) x) := by
  have h := total forever (fun n : Nat => (n,n+1)) id (fun _ => ⟨1,.done rfl⟩) x
  rw [Nested.square, Nested.spec, outer_eq, ofList_cons, ← Observations.cons_principal,
    Observations.flatMap_cons, Function.comp_apply, h, Observations.append_stream]

def emptyRows := Nested.step forever (fun _ : Unit => .inl (none : Option (Nat × Unit)))
  (fun _ => ())

theorem search (x : Nat) : meaning emptyRows (x,none) = ⊥ := by
  apply bot_unique
  apply (meaning_lub _ _).2
  rintro _ ⟨n,rfl⟩
  suffices ∀ s, observe emptyRows n s = .bottom by
    simp only [this]
    exact le_rfl
  clear x
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rintro ⟨x,_|u⟩
    · exact ih (x+1,some ())
    · exact ih (x,none)

end Examples.NestedRows

namespace Examples.NestedRows
open Progress Progress.Sequence

/-- Exact number of pulls until the terminal outer check, including the
silent transition at each row boundary. -/
def budget (len : Expr) (xs : List Nat) :=
  (xs.map fun x => denote len x + 3).sum + 1

private theorem send (len value : Expr) (xs ys : List Nat) (y n : Nat) :
    (collect (emit len value))^[n+1] (ys,some (.send xs n y)) =
      (ys ++ List.replicate n y,some (.fetch xs)) := by
  induction n generalizing ys with
  | zero => simp [collect, emit]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (collect (emit len value))^[n+1] (ys ++ [y],some (.send xs n y)) = _
    rw [ih, List.append_assoc, List.replicate_succ]
    rfl

theorem completed (len value : Expr) (xs ys : List Nat) :
    (collect (emit len value))^[budget len xs] (ys,some (.fetch xs)) =
      (ys ++ xs.flatMap (fun x => List.replicate (denote len x) (denote value x)),none) := by
  induction xs generalizing ys with
  | nil => simp [budget, collect, emit]
  | cons x xs ih =>
    have h : budget len (x :: xs) = budget len xs + (denote len x + 1) + 2 := by
      simp only [budget, List.map_cons, List.sum_cons]
      omega
    rw [h, Function.iterate_add_apply, Function.iterate_add_apply]
    change (collect (emit len value))^[budget len xs]
      ((collect (emit len value))^[denote len x + 1]
        (ys,some (.send xs (lower len x) (lower value x)))) = _
    rw [lower_eq, lower_eq, send, ih, List.append_assoc, List.flatMap_cons]

theorem sum_after_cuts (len value : Expr) (xs ns : List Nat)
    (h : ns.sum = budget len xs) :
    (session (emit len value) (.fetch xs) ns).1.sum =
      (xs.flatMap (fun x => List.replicate (denote len x) (denote value x))).sum := by
  rw [history, h, completed]
  rfl

end Examples.NestedRows
