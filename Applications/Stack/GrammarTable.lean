import Applications.Stack.CommandDriver
import Applications.Languages.FiniteGrammar

/-! Finite binary grammar tables as typed stack programs. -/
namespace GrammarTable
open FirstOrderCompiler StreamBlocks CommandDriver

structure Row where
  key : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def applyRow (r : Row) (b : Bool) := if b then r.high else r.low

def lookup : List Row → Nat → Bool → Nat
  | [],_,_ => 0
  | r::rs,n,b => if n = r.key then applyRow r b else lookup rs n b

abbrev Body := Block Op [.base,.base] (.prod .unit .base)

def emit : List Row → Body
  | [] => .give (.pair .unit (lit 0))
  | r::rs =>
    .branch (.prim (.equal r.key) (state .base))
      (.branch (.var .here) (.give (.pair .unit (lit r.high))) (.give (.pair .unit (lit r.low))))
      (emit rs)

theorem semantics (rs : List Row) (n : Nat) (b : Bool) :
    (emit rs).eval scalar test (((),n),b.toNat) = ((),lookup rs n b) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [emit,Block.eval,lookup]
    change (if test (if n = r.key then 1 else 0) then _ else _) = _
    by_cases e : n = r.key
    · cases b <;> simp only [e,↓reduceIte] <;> rfl
    · simp [test,e,ih]

theorem actual (rs : List Row) (n : Nat) (b : Bool) :
    build (emit rs) n b = ((),lookup rs n b) := by
  rw [build,machine_eq,semantics]

open FiniteGrammar

structure Image (O : Type) where
  start : Nat
  rows : List Row
  outputs : List O
  deriving DecidableEq, Repr

variable {A O : Type} [DecidableEq O]

def read (x : Image O) (fallback : O) (n : Nat) := x.outputs[n]?.getD fallback

def direct (g : Grammar A) (view : List A → O) : Image O :=
  let ns := List.range (classes g view).length
  ⟨code g view [], ns.map (fun n => ⟨n,delta g view n false,delta g view n true⟩),
    ns.map (out g view)⟩

def Valid (g : Grammar A) (view : List A → O) (x : Image O) :=
  x.start = code g view [] ∧ ∀ n ∈ List.range (classes g view).length,
    x.outputs[n]? = some (out g view n) ∧
    ∀ b, lookup x.rows n b = delta g view n b

theorem lookup_map (f : Nat → Bool → Nat) (ns : List Nat) (n : Nat) (b : Bool) (h : n ∈ ns) :
    lookup (ns.map fun i => ⟨i,f i false,f i true⟩) n b = f n b := by
  induction ns with
  | nil => contradiction
  | cons i ns ih =>
    by_cases e : n = i
    · subst i; cases b <;> simp [lookup,applyRow]
    · simp [lookup,e, ih (by simpa [e] using h)]

theorem valid (g : Grammar A) (view : List A → O) : Valid g view (direct g view) := by
  refine ⟨rfl,fun n hn => ⟨?_, fun b => lookup_map _ _ _ _ hn⟩⟩
  simp [direct, List.mem_range.mp hn]

instance (g : Grammar A) (view : List A → O) (x : Image O) :
    Decidable (Valid g view x) := by unfold Valid; infer_instance

theorem stack (rs : List Row) (n : Nat) (b : Bool) {t : List Ty} (z : StackMachine.Stack Nat t) :
    ((emit rs).emit t).execute scalar test ((((),n),b.toNat),z) =
      ((((),lookup rs n b),z),(emit rs).trace scalar test t (((),n),b.toNat)) := by
  rw [Block.sound,semantics]

theorem step (g : Grammar A) (view : List A → O) {x : Image O} (h : Valid g view x)
    (w : Word) (b : Bool) :
    build (emit x.rows) (code g view w) b = ((),code g view (w ++ [b])) := by
  rw [actual,(h.2 _ (cover g view w)).2 b,commute]

theorem readout (g : Grammar A) (view : List A → O) {x : Image O} (h : Valid g view x)
    (w : Word) (fallback : O) :
    read x fallback (code g view w) = view (answers g w) := by
  simp [read,(h.2 _ (cover g view w)).1,observe]

end GrammarTable
