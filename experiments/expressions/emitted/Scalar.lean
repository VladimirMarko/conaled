import Applications.Stack.StreamBlocks
import InstalledPairs

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks
open FirstOrderCompiler StackMachine

inductive Op : Ty → Ty → Type
  | lit : Nat → Op .unit .base
  | inc : Op .base .base
  | add : Op (.prod .base .base) .base
  | rem : Op (.prod .base .base) .base
  | lt : Op (.prod .base .base) .base

def denote : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .lit n, _ => n
  | _, _, .inc, n => n+1
  | _, _, .add, (a,b) => a + b
  | _, _, .rem, (a,b) => a % b
  | _, _, .lt, (a,b) => if a < b then 1 else 0

def test (n : Nat) := n != 0

abbrev two := Ty.prod .base .base
abbrev pos := Ty.prod two two
abbrev out := Ty.prod (.prod .base two) pos
abbrev E := Term Op [pos] .base
abbrev Body := Block Op [pos] out

def num {Γ : Ctx} (i : Nat) : Term Op Γ .base := .prim (.lit i) .unit
def seed : Term Op [] pos := .pair (.pair (num 0) (num 0)) (.pair (num 0) (num 0))

def i : E := .fst (.fst (.var .here))
def j : E := .snd (.fst (.var .here))
def flag : E := .fst (.snd (.var .here))
def held : E := .snd (.snd (.var .here))

def send (tag : Nat) (x y l r h v : E) : Body :=
  .give (.pair (.pair (num tag) (.pair x y)) (.pair (.pair l r) (.pair h v)))

def silent (l r h v : E) : Body := send 1 (num 0) (num 0) l r h v

def left (p : Nat) : Body :=
  .branch (.prim .rem (.pair i (num p)))
    (silent (.prim .inc i) j (num 0) (num 0))
    (silent (.prim .inc i) j (num 1) i)

def right (q : Nat) : Body :=
  .branch (.prim .rem (.pair j (num q)))
    (silent i (.prim .inc j) flag held)
    (send 2 held j i (.prim .inc j) (num 0) (num 0))

def stop : Body := send 0 (num 0) (num 0) i j flag held

def body (p q : Nat) (bound : Option Nat) : Body :=
  .branch flag (match bound with
    | none => right q
    | some n => .branch (.prim .lt (.pair j (num n))) (right q) stop) (left p)

open CounterZip Progress.Sequence

def pack (s : Small) : Val Nat pos :=
  ((s.left,s.right), match s.held with | none => (0,0) | some x => (1,x))

def unpackAt (a : Ty) (v : Val Nat (.prod (.prod .base two) a)) :
    Option (State × Val Nat a) ⊕ Val Nat a :=
  match v.1.1 with
  | 0 => .inl none
  | 1 => .inr v.2
  | _+2 => .inl (some (v.1.2,v.2))

abbrev unpack := unpackAt pos

def rule (p q : Nat) (limit : Option Nat) : Step Small State := fun s =>
  match limit, s.held with
  | some n, some _ => if s.right < n then embed (schedule p q) s else .inl none
  | _, _ => embed (schedule p q) s

def direct (p q : Nat) (limit : Option Nat) : Step (Val Nat pos) State :=
  fun s => unpack ((body p q limit).eval denote test ((),s))

theorem correct (p q : Nat) (limit : Option Nat) :
    Simulates (rule p q limit) (direct p q limit) pack := by
  rintro ⟨a,b,_|x⟩
  · cases limit <;> by_cases h : a % p = 0 <;>
      simp [direct, body, Block.eval, flag, left, i, j, num, silent, send, rule, embed,
        pack, test, denote, schedule, FirstOrderCompiler.eval, lookup, unpack, unpackAt, h]
  · cases limit with
    | none =>
      by_cases h : b % q = 0 <;>
        simp [direct, body, Block.eval, flag, right, held, i, j, num, silent, send, rule, embed,
          pack, test, denote, schedule, FirstOrderCompiler.eval, lookup, unpack, unpackAt, h]
    | some n =>
      by_cases h : b % q = 0 <;> by_cases k : b < n <;>
        simp [direct, body, Block.eval, flag, right, held, i, j, num, silent, send, rule, embed,
          pack, test, denote, schedule, FirstOrderCompiler.eval, lookup, unpack, unpackAt, h, k, stop]

end StreamBlocks
