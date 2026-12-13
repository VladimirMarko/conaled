import Updates
import Examples.NestedSetting

/-! In the second context a guard can name the first generic choice. -/
set_option autoImplicit false
set_option warningAsError true
namespace ContextProgram
open Updates SquareKit.Internal.FiniteSetting SquareKit.Internal.NestedSetting
open Examples.NestedSetting

inductive Test (depth : Nat) where
  | positive
  | left (index : Fin depth)

structure Schema where
  initial : List (Test 0)
  next : List (Test 1)

def reference : Schema := ⟨[.positive], [.left 0]⟩

def Check {d : Nat} (n : Nat) (env : Fin d → Bool) : Test d → Prop
  | .positive => 0 < n
  | .left i => env i = true

def Holds {d : Nat} (p : List (Test d)) (n : Nat) (env : Fin d → Bool) : Prop :=
  let alg : Algebra (Test d) (Option Prop) :=
    ⟨none, fun t rest => some (match rest with
      | none => Check n env t
      | some q => Check n env t ∧ q)⟩
  (run alg p).getD True

def Schema.baseDisplay (s : Schema) : Presentation Nat :=
  ⟨fun n => Holds s.initial n Fin.elim0⟩

def Schema.nextDisplay (s : Schema) : Presentation (Total s.baseDisplay) :=
  ⟨fun a => Holds s.next a.1 (fun _ => a.2.isLeft)⟩

example : reference.baseDisplay = first := rfl
example : reference.nextDisplay = second := rfl

theorem no_fixed_second : ¬ ∃ q : Nat → Prop, ∀ a : Total reference.baseDisplay,
    reference.nextDisplay.Parameter a ↔ q a.1 := by
  rintro ⟨q, h⟩
  exact second_really_depends.2 ((h ⟨1,.inr ()⟩).mpr
    ((h ⟨1,.inl ⟨Nat.zero_lt_succ 0⟩⟩).mp second_really_depends.1))

-- A generic extension in the source chooses a Boolean with a proof
-- obligation on the left alternative. Its next environment sees the bit.
structure Point (s : Schema) where
  n : Nat
  a : Bool
  b : Bool
  admit_first : a = true → Holds s.initial n Fin.elim0
  admit_second : b = true → Holds s.next n (fun _ => a)

def branch {P : Prop} (b : Bool) (h : b = true → P) : PLift P ⊕ Unit :=
  if e : b = true then .inl ⟨h e⟩ else .inr ()

theorem reads {P : Prop} (b : Bool) (h : b = true → P) :
    (branch b h).isLeft = b := by cases b <;> rfl

variable {s : Schema}

def decode (x : Point s) : Nested s.baseDisplay s.nextDisplay :=
  ⟨⟨x.n, branch x.a x.admit_first⟩, branch x.b (fun h => by
    change Holds s.next x.n (fun _ => (branch x.a x.admit_first).isLeft)
    rw [reads]
    exact x.admit_second h)⟩

def encodePoint (x : Nested s.baseDisplay s.nextDisplay) : Point s where
  n := x.1.1
  a := x.1.2.isLeft
  b := x.2.isLeft
  admit_first := by
    rcases x with ⟨⟨n, a⟩, b⟩
    cases a with
    | inl p => exact fun _ => p.down
    | inr _ => exact fun h => False.elim (Bool.false_ne_true h)
  admit_second := by
    rcases x with ⟨⟨n, a⟩, b⟩
    cases b with
    | inl p => exact fun _ => p.down
    | inr _ => exact fun h => False.elim (Bool.false_ne_true h)

def points (s : Schema) : Point s ≃ Nested s.baseDisplay s.nextDisplay where
  toFun := decode
  invFun := encodePoint
  left_inv := by rintro ⟨n, a, b, ha, hb⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨⟨n, a⟩, b⟩; cases a <;> cases b <;> rfl


-- Interpret a guard list again, this time computing whether to take the
-- left branch. The default for the empty list is true.
def accepts {d : Nat} (p : List (Test d)) (n : Nat) (env : Fin d → Bool) : Bool :=
  run (⟨true, fun t rest => (match t with
    | .positive => decide (0 < n)
    | .left i => env i) && rest⟩ : Algebra (Test d) Bool) p

theorem correct {d : Nat} (p : List (Test d)) (n : Nat) (env : Fin d → Bool) :
    accepts p n env = true ↔ Holds p n env := by
  induction p with
  | nil => exact iff_of_true rfl trivial
  | cons t p ih =>
    have step : Holds (t :: p) n env ↔ Check n env t ∧ Holds p n env := by
      dsimp only [Holds]
      rw [run]
      generalize run _ p = rest
      cases rest <;> simp
    rw [step, ← ih]
    cases t <;> simp [Check, accepts, run]

def choose (s : Schema) (n : Nat) : Point s where
  n := n
  a := accepts s.initial n Fin.elim0
  b := accepts s.next n (fun _ => accepts s.initial n Fin.elim0)
  admit_first := (correct _ _ _).mp
  admit_second := (correct _ _ _).mp
def chosen : Nat → Point reference
  | 0 => ⟨0, false, false, fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h)⟩
  | n+1 => ⟨n+1, true, true, fun _ => Nat.zero_lt_succ n, fun _ => rfl⟩

theorem selected_point (n : Nat) : decode (chosen n) = classify selected n := by
  cases n <;> rfl

inductive Change where
  | succ
  | twice

def change (c : Change) : Nat → Nat :=
  match c with
  | .succ => Nat.succ
  | .twice => fun n => 2*n

def index := run (⟨id, fun c rest => change c ∘ rest⟩ : Algebra Change (Nat → Nat))

theorem index_append (p q : List Change) : index (p ++ q) = index p ∘ index q := by
  induction p with
  | nil => rfl
  | cons c p ih => exact congrArg (fun f => change c ∘ f) ih

theorem choose_reference (n : Nat) : choose reference n = chosen n := by
  cases n <;> rfl

def atIndex (p : List Change) (n : Nat) : Point reference := choose reference (index p n)

def datum (x : Point reference) : Payload (decode x) := by
  change Fin (if (branch x.b _).isLeft then x.n + 2 else 1)
  rw [reads]
  exact if h : x.b = true then by rw [ite_eq_left h]; exact ⟨x.n+1, Nat.lt_succ_self _⟩
    else by rw [ite_eq_right h]; exact ⟨0, Nat.zero_lt_succ _⟩

theorem payload (p : List Change) (n : Nat) :
    (⟨decode (atIndex p n), datum (atIndex p n)⟩ : (a : Nested first second) × Payload a) =
    ⟨map first second (index p) (classify (argumentSub selected (index p)) n),
      termSub payloadChoice (index p) (classify (argumentSub selected (index p)) n)⟩ := by
  change _ = (⟨classify selected (index p n), payloadChoice (classify selected (index p n))⟩ : (a : Nested first second) × Payload a)
  unfold atIndex
  cases index p n <;> rfl

example : (datum (atIndex [.succ, .twice] 2)).val = 6 := rfl
example : (datum (atIndex [.succ, .twice] 0)).val = 2 ∧
    (datum (atIndex [.twice, .succ] 0)).val = 3 := ⟨rfl, rfl⟩

#print axioms correct
#print axioms index_append
#print axioms points
#print axioms no_fixed_second
#print axioms payload
end ContextProgram
