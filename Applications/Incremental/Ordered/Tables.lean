import Applications.Incremental.Ordered.Edit
import Applications.Languages.Machines

/-! A word acts on every possible incoming state. Materializing this
function keeps root observation to one lookup and one nullable test. -/
namespace Incremental.Ordered
open LanguageDerivatives Sequences.OrderedSummary
variable {q : Nat} {A : Type}

structure Table (q : Nat) where
  cells : Vector (Fin q) q
  deriving DecidableEq, Repr

namespace Table

def get (t : Table q) (s : Fin q) := t.cells[s.val]

def tabulate (f : Fin q → Fin q) : Table q := ⟨Vector.ofFn f⟩

@[simp] theorem get_tabulate (f : Fin q → Fin q) (s : Fin q) :
    (tabulate f).get s = f s := by simp [get,tabulate]

@[ext] theorem ext {x y : Table q} (h : ∀ s, x.get s = y.get s) : x = y := by
  cases x
  cases y
  congr 1
  exact Vector.ext fun i hi => h ⟨i,hi⟩

instance : One (Table q) := ⟨tabulate id⟩
instance : Mul (Table q) := ⟨fun l r => tabulate fun s => r.get (l.get s)⟩

@[simp] theorem get_one (s : Fin q) : (1 : Table q).get s = s :=
  get_tabulate id s

@[simp] theorem get_mul (l r : Table q) (s : Fin q) :
    (l*r).get s = r.get (l.get s) := get_tabulate _ _

instance : Monoid (Table q) where
  one_mul t := by ext; simp
  mul_one t := by ext; simp
  mul_assoc l r t := by ext; simp

end Table

variable (m : Machine A (Fin q))

def letter (a : A) := Table.tabulate fun s => m.next s a

def transition (w : List A) := summary (letter m) w

theorem segment (l r : List A) (s : Fin q) :
    (transition m (l++r)).get s = (transition m r).get ((transition m l).get s) := by
  simp [transition]

def accept (s : Fin q) (t : Table q) := m.nullable (t.get s)

theorem accept_eq (s : Fin q) (w : List A) :
    accept m s (transition m w) = m.run s w := by
  induction w generalizing s with
  | nil => simp [accept,transition,Machine.run]
  | cons a w ih =>
    change accept m s (transition m ([a]++w)) = _
    rw [Machine.run,← ih]
    simp only [accept,segment,Table.get_tabulate,
      show transition m [a] = letter m a by simp [transition],letter]

theorem recognition (s : Fin q) (w : List A) (ps : List (Nat × A)) :
    let op := observe (letter m) (accept m s)
    op.observe (op.replay (op.init w) ps) =
      m.run s (ps.foldl (substitutions A).update w) :=
  (history (letter m) (accept m s) w ps).trans (accept_eq m s _)

end Incremental.Ordered
