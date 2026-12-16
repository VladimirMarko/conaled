import Applications.Progress.Sequence
import Squares
import SquareKit.IndexedCompositional

/-! Open pure pipelines. Substitution duplicates a machine description at
each occurrence. It does not connect two readers to one mutable cursor. -/

set_option autoImplicit false
set_option warningAsError true

namespace Progress.Sequence
open SquareKit PartialSpine IndexedCompositional

universe u v w

structure Source (A : Type u) where
  State : Type u
  seed : State
  step : Step State A

def decode {A : Type u} (s : Source A) := meaning s.step s.seed

inductive Op : Type u → Type (u+1)
  | map {A B : Type u} : (A → B) → Op B
  | filter {A : Type u} : (A → Bool) → Op A
  | zip (A B : Type u) : Op (A × B)

abbrev Op.arity : {A : Type u} → Op A → Nat
  | _, .map _ | _, .filter _ => 1
  | _, .zip _ _ => 2

abbrev signature : Signature (Type u) where
  Op := Op
  arity := Op.arity
  child
    | .map (A := A) _, _ => A
    | .filter (A := A) _, _ => A
    | .zip A B, i => if i.val = 0 then A else B

abbrev Children (D : Type u → Type v) {A : Type u} (o : Op A) :=
  ∀ i, D (signature.child o i)

def machine : {A : Type u} → (o : Op A) → Children Source o → Source A
  | _, .map f, x => ⟨(x 0).State, (x 0).seed, through (some ∘ f) (x 0).step⟩
  | _, .filter f, x => ⟨(x 0).State, (x 0).seed,
      through (fun a => if f a then some a else none) (x 0).step⟩
  | _, .zip _ _, x =>
    ⟨Cursor (x 0).State (x 1).State _, ⟨(x 0).seed, (x 1).seed, none⟩,
      pair (x 0).step (x 1).step⟩

noncomputable def semantic : {A : Type u} → (o : Op A) →
    Children Observations o → Observations A
  | _, .map f, x => Observations.map f (x 0)
  | _, .filter f, x => Observations.filter (some ∘ f) (x 0)
  | _, .zip _ _, x => Observations.zipLeft (x 0) (x 1)

abbrev rep (A : Type u) : Squares.Rep.{u+1} := ⟨Source A, ULift.{u+1} (Observations A), fun r => ⟨decode r⟩⟩

abbrev args {A : Type u} (o : Op A) : Squares.Rep.{u+1} :=
  ⟨Children Source o, ULift.{u+1} (Children Observations o), fun x => ⟨fun i => decode (x i)⟩⟩

noncomputable def primitive {A : Type u} (o : Op A) : Squares.Square (args o) (rep A) where
  impl := machine o
  spec := fun x => ⟨semantic o x.down⟩
  commutes x := by
    apply congrArg ULift.up
    cases o with
    | map f => exact map_square f (x 0).step (x 0).seed
    | filter f => exact filter_square f (x 0).step (x 0).seed
    | zip A B => exact pair_square (x 0).step (x 1).step (x 0).seed (x 1).seed

variable {X : Type u → Type v} {Y : Type u → Type w} {A : Type u}

abbrev Pipeline := Term signature

theorem commute (r : ∀ i, X i → Source i) (d : ∀ i, X i → Observations i)
    (leaves : ∀ i x, decode (r i x) = d i x) (p : Pipeline X A) :
    decode (p.fold machine r) = p.fold semantic d := by
  induction p with
  | leaf x => exact leaves _ x
  | node op terms ih =>
    simp only [Term.fold]
    exact (congrArg ULift.down ((primitive op).commutes (fun i => (terms i).fold machine r))).trans
      (congrArg (semantic op) (funext ih))

theorem substitute (r : ∀ i, Y i → Source i) (d : ∀ i, Y i → Observations i)
    (leaves : ∀ i x, decode (r i x) = d i x)
    (f : ∀ i, X i → Pipeline Y i) (p : Pipeline X A) :
    decode ((p.bind f).fold machine r) =
      p.fold semantic (fun i x => (f i x).fold semantic d) :=
  (commute r d leaves _).trans (Term.fold_bind semantic f d p)

end Progress.Sequence

namespace Progress.Sequence
open SquareKit PartialSpine IndexedCompositional

namespace Pipeline
universe u v
variable {X : Type u → Type v} {A B : Type u}

def send (f : A → B) (x : Pipeline X A) : Pipeline X B :=
  .node (Op.map f) (fun _ => x)

def keep (p : A → Bool) (x : Pipeline X A) : Pipeline X A :=
  .node (Op.filter p) (fun _ => x)

def combine (x : Pipeline X A) (y : Pipeline X B) : Pipeline X (A × B) :=
  .node (Op.zip A B) (Fin.cases x (Fin.cases y (fun i => i.elim0)))

end Pipeline

end Progress.Sequence

namespace Progress.Sequence
open SquareKit PartialSpine
universe u v w

theorem silence {S A : Type u} {p : Step S A} {s t : S} (eq : p s = .inr t) :
    meaning p s = meaning p t := by
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨_|n,h⟩
    · exact ⟨0,h⟩
    · exact ⟨n,by simpa only [observe,eq] using h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by simpa only [observe,eq] using h⟩

theorem cancel {X : Type u → Type v} {A : Type u} {B : Type w}
    (view : Observations A → B) (p : Pipeline X A)
    (r : ∀ i, X i → Source i) (round : ∀ i, Source i → Source i)
    (ok : ∀ i x, decode (round i (r i x)) = decode (r i x)) :
    view (decode (p.fold machine (fun i x => round i (r i x)))) =
      view (decode (p.fold machine r)) :=
  congrArg view ((commute _ _ ok p).trans (commute r _ (fun _ _ => rfl) p).symm)

/-- A change of representation that adds one silent step before the first demand. -/
def delay {A : Type u} (r : Source A) : Source A where
  State := Option r.State
  seed := none
  step
    | none => .inr (some r.seed)
    | some s => Sum.map (Option.map (Prod.map id some)) some (r.step s)

theorem delay_decode {A : Type u} (r : Source A) : decode (delay r) = decode r := by
  have sim : Simulates r.step (delay r).step some := fun _ => rfl
  exact (silence (p := (delay r).step) (s := none) (t := some r.seed) rfl).trans
    (sim.meaning_eq r.seed)

end Progress.Sequence
