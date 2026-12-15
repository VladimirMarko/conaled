import StreamEquations
import SquareKit.EquationTranspose

/-! One cons layer with a supplied tail. Adding a coordinate query
retains the original equations even when the query violates their meaning. -/

set_option autoImplicit false
set_option warningAsError true

namespace Progress.StreamViews
open SquareKit.EquationTranspose
variable {A S : Type}

inductive Query
  | head
  | tail

def layer (A : Type) : Signature.{0,0,0} Unit where
  Constructor _ := Unit
  Observer _ := Query
  Fields _ := A × Stream' A
  Arguments _ := Unit
  Result d := match d with
    | .head => A
    | .tail => Stream' A

inductive Op (A : Type) : Type → Type → Type 1
  | read : Op A ((A × Stream' A) × Nat) A

def interpret {X Y : Type} : Op A X Y → X → Y
  | .read => fun p => (Stream'.cons p.1.1 p.1.2).get p.2

def columns (A : Type) : DataProgram (layer A) (Op A) where
  body _ d _ := match (show Query from d) with
    | .head => .fst (.var .first)
    | .tail => .snd (.var .first)

theorem columns_roundtrip (A : Type) :
    untranspose (transpose (columns A)) = columns A :=
  untranspose_transpose _

def fields (c : Coalgebra S A) (s : S) := ((c s).1, Stream'.corec' c (c s).2)

def readLayer (p : A × Stream' A) : Stream' A :=
  let ask := (transpose (columns A)).construct interpret (i := ()) () p
  Stream'.cons (ask Query.head ()) (ask Query.tail ())

theorem read_fields (c : Coalgebra S A) (s : S) :
    readLayer (fields c s) = Stream'.corec' c s :=
  (Stream'.corec'_eq c s).symm

theorem recover (u : Stream' A) : readLayer (u.head, u.tail) = u :=
  Stream'.eta _

abbrev extended (A : Type) :=
  (layer A).addObservers (fun _ => Unit) (fun _ => Nat) (fun _ => A)

def addRead (A : Type) (correct : Bool) : DataProgram (extended A) (Op A) :=
  (columns A).addObservers (fun _ => Unit) (fun _ => Nat) (fun _ => A)
    fun _ _ _ => if correct then .prim .read (.pair (.var .first) (.var .second))
      else .fst (.var .first)

theorem old_cell (A : Type) (b : Bool) (d : Query) :
    (addRead A b).body () (.inl d) () = (columns A).body () d () := rfl

def run (b : Bool) (p : A × Stream' A) (n : Nat) : A :=
  (transpose (addRead A b)).construct interpret (i := ()) () p (.inr ()) n

theorem exchange (b : Bool) (p : A × Stream' A) (n : Nat) :
    run b p n = (addRead A b).observe interpret (i := ()) (.inr ()) ⟨(), p⟩ n :=
  transpose_preserves (addRead A b) interpret (i := ()) () p (.inr ()) n

theorem coordinate (c : Coalgebra S A) (s : S) (n : Nat) :
    run true (fields c s) n = (Stream'.corec' c s).get n :=
  congrArg (fun u : Stream' A => u.get n) (read_fields c s)

theorem incoherent (c : Coalgebra S A) (s : S) (h : (c s).1 ≠ (c (c s).2).1) :
    run false (fields c s) 1 ≠ (Stream'.corec' c s).get 1 := by
  rw [← read_fields c s]
  change (c s).1 ≠ (Stream'.corec' c (c s).2).head
  rwa [(describes_corec c _).1]

end Progress.StreamViews

namespace Progress.StreamViews
variable {A : Type}

/-- A pure consumer applied to one observation. -/
def command (u : Stream' A) (i : Nat) (R : Type) (k : A → R) : R :=
  k (u.get i)

theorem commands_eq_iff (u v : Stream' A) : command u = command v ↔ u = v := by
  refine ⟨fun eq => ?_, congrArg command⟩
  funext i
  exact congrArg (fun q => q i A id) eq

/-- An arbitrary family of commands comes from observations exactly when
it commutes with postcomposition on results. -/
theorem representable_iff (q : Nat → (R : Type) → (A → R) → R) :
    (∃ u, q = command u) ↔
      ∀ (n : Nat) (R T : Type) (k : A → R) (f : R → T), q n T (f ∘ k) = f (q n R k) := by
  constructor
  · rintro ⟨u, rfl⟩
    intros
    rfl
  · intro natural
    refine ⟨fun i => q i A id, ?_⟩
    funext i R k
    exact natural i A R id k

/-- A fixed Boolean answer type permits consumers that inspect two inputs. -/
theorem conjunction_not_evaluation :
    ¬ ∃ b : Bool, ∀ k : Bool → Bool, (k false && k true) = k b := by
  rintro ⟨b, eq⟩
  cases b with
  | false => exact Bool.noConfusion (eq Bool.not)
  | true => exact Bool.noConfusion (eq id)

end Progress.StreamViews
