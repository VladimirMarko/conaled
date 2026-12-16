import Target

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks
open Progress.Sequence CounterZip SquareKit IndexedCompositional

def output (p q : Nat) : Source State :=
  ⟨_,(generate p q none).beginAt,(generate p q none).step⟩

universe v w z
variable {X : Type → Type v} {Y : Type → Type w} {Z : Type → Type z} {A : Type}

def interpret (r : ∀ i, X i → Source i) (t : Pipeline X A) :=
  decode (t.fold machine r)

theorem replacement (r s : ∀ i, X i → Source i)
    (h : ∀ i x, decode (r i x) = decode (s i x)) (t : Pipeline X A) :
    interpret r t = interpret s t :=
  (commute _ _ h t).trans (commute s _ (fun _ _ => rfl) t).symm

theorem identity (r : ∀ i, X i → Source i) (t : Pipeline X A) :
    interpret r (t.bind (fun _ => Term.leaf)) = interpret r t := by
  rw [Term.bind_leaf]

theorem associate (r : ∀ i, Z i → Source i)
    (f : ∀ i, X i → Pipeline Y i) (g : ∀ i, Y i → Pipeline Z i) (t : Pipeline X A) :
    interpret r ((t.bind f).bind g) = interpret r (t.bind (fun i x => (f i x).bind g)) := by
  rw [Term.bind_assoc]

inductive Inlet : Type → Type
  | pairs : Inlet State

def attach (s : Source State) : ∀ i, Inlet i → Source i
  | _, .pairs => s

theorem context (p q : Nat) (t : Pipeline Inlet A) :
    interpret (attach (output p q)) t = interpret (attach (authored p q)) t := by
  apply replacement
  rintro _ ⟨⟩
  exact sequence p q

end StreamBlocks
