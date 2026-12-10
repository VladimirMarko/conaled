import SquareKit.ClosurePersistence
import Examples.ClosureCode

/-! Version 1 persists the explicit #797 caller using its single addition
primitive and exact tagged natural payloads. It does not persist Lean functions. -/
namespace Examples.ClosurePersistence
open CategoricalCompiler SquareKit SquareKit.ClosureCode SquareKit.ClosurePersistence
open ExecutableHigherOrder.IndependentCaller

/-- Little-endian binary digits in the finite tree grammar. Zero is an atom;
each positive number has a digit and the encoding of its quotient by two. -/
def encodeNat (n : Nat) : Tree :=
  if n = 0 then .atom 0
  else .fork (.atom (if n % 2 = 0 then 0 else 1)) (encodeNat (n / 2))
termination_by n
decreasing_by omega

/-- Noncanonical leading zero digits are accepted but canonical encoding never
produces them. Non-digit atoms and malformed node shapes are rejected. -/
def decodeNat : Tree → Option Nat
  | .atom 0 => some 0
  | .fork (.atom 0) rest => (decodeNat rest).map (2 * ·)
  | .fork (.atom 1) rest => (decodeNat rest).map (2 * · + 1)
  | _ => none

@[simp] theorem decodeNat_encodeNat (n : Nat) : decodeNat (encodeNat n) = some n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [encodeNat]
      by_cases hz : n = 0
      · simp [hz, decodeNat]
      · have hd : n / 2 < n := by omega
        have ht := ih (n / 2) hd
        by_cases he : n % 2 = 0
        · simp [hz, he, decodeNat, ht]
          omega
        · simp [hz, he, decodeNat, ht]
          omega

def baseCodec : SquareKit.Codec (Nat × Bool) Tree where
  encode x := .fork (encodeNat x.1) (.atom (if x.2 then 1 else 0))
  decode
    | .fork n (.atom 0) => (decodeNat n).map (·, false)
    | .fork n (.atom 1) => (decodeNat n).map (·, true)
    | _ => none
  roundtrip := by
    rintro ⟨n, tag⟩
    cases tag <;> simp

/-- The entire version-1 primitive table. No artifact can extend this table. -/
def primitiveCodec : SquareKit.Codec (PrimitivePacket Prim) Tree where
  encode
    | ⟨_, _, .add⟩ => .atom 0
  decode
    | .atom 0 => some ⟨.prod .base .base, .base, .add⟩
    | _ => none
  roundtrip := by
    rintro ⟨a, b, p⟩
    cases p
    rfl

def schema : Schema (Nat × Bool) Prim := ⟨baseCodec, primitiveCodec⟩

/-- Version 1 fixes the schema in this module, the addition table above,
the tree byte grammar, and tagged binary-natural base codec. -/
def version : UInt8 := 1

abbrev V := Value (Nat × Bool) Prim

def body : Code Prim (.prod (context [.base, .arr .base .base]) .base) .base :=
  compile (rawTarget Prim)
    (.app (.var (.there (.there .here)))
      (.prim .add (.pair (.var (.there .here)) (.var .here))))

def selected (k scalar : Nat) : V (.arr .base .base) :=
  .closure body (ClosureCode.Caller.environment k scalar)

/-- This is the exact returned explicit closure, not an independently chosen
affine function with merely equal decoded results. -/
theorem selected_returned (k scalar : Nat) :
    ClosureCode.Caller.returned k scalar =
      some (selected k scalar,
        .leaf (.create (ClosureCode.Caller.environment k scalar).cells)) := rfl

def artifact (f : V (.arr .base .base)) : List UInt8 := save schema version f

def reload (bytes : List UInt8) (maxBytes : Nat := 65536) (depth : Nat := 1024) :
    Except Error (V (.arr .base .base)) :=
  load schema version (.arr .base .base) maxBytes depth bytes

def invoke (f : V (.arr .base .base)) (x : Nat) (fuel : Nat := 128) :
    Option ((Nat × Bool) × Trace) := do
  let (.base y, tr) ← execute ClosureCode.Caller.operations fuel .apply
    (.pair f (.base (x, false)))
  pure (y, tr)

def runArtifact (bytes : List UInt8) (x : Nat) (fuel : Nat := 128) :
    Except Error (Option ((Nat × Bool) × Trace)) :=
  (reload bytes).map (fun f => invoke f x fuel)

example (a : Ty) (v : V a) :
    load schema version a (3 + (encodeValue schema v).byteSize)
      (encodeValue schema v).height (save schema version v) = .ok v :=
  load_save schema version v _ _ (Nat.le_refl _) (Nat.le_refl _)

example (t : Term Prim Γ (.arr a b)) (env : V (context Γ)) :
    ∃ f tr,
      (∀ fuel, tr.height ≤ fuel →
        execute ClosureCode.Caller.operations fuel (compile (rawTarget Prim) t) env =
          some (f, tr)) ∧
      load schema version (.arr a b) (3 + (encodeValue schema f).byteSize)
        (encodeValue schema f).height (save schema version f) = .ok f ∧
      f.decode Prod.fst meaning = eval meaning t (env.decode Prod.fst meaning) :=
  compile_save_reload schema version ClosureCode.Caller.correct ClosureCode.Caller.total t env

def summary (bytes : List UInt8) (x : Nat) (fuel : Nat := 128) :
    Except Error (Option (Nat × Bool)) :=
  (runArtifact bytes x fuel).map (fun result => result.map Prod.fst)

#guard summary (artifact (selected 3 4)) 5 == .ok (some (28, true))
#guard summary (artifact (selected 5 2)) 7 == .ok (some (46, true))
#guard summary (artifact (selected 3 4)) 5 0 == .ok none

/-- Swap the two scalar captures across the nested environment while preserving
its type. This must decode successfully but produce a different selected result. -/
def swapped : V (.arr .base .base) :=
  .closure body (.pair (.pair .unit
    (.closure (ClosureCode.Caller.affineCode 3) (.base (4, true)))) (.base (1, true)))

def reversed : V (.arr .base .base) :=
  .closure (compile (rawTarget Prim)
    (.prim .add (.pair
      (.app (.var (.there (.there .here))) (.var .here))
      (.var (.there .here)))))
    (ClosureCode.Caller.environment 3 4)

#guard summary (artifact swapped) 5 == .ok (some (22, true))
#guard summary (artifact reversed) 5 == .ok (some (20, true))
#guard artifact swapped != artifact (selected 3 4)

/-- Equal decoded scalars do not permit dropping the selected Boolean tag. -/
def tagFalse : V (.arr .base .base) :=
  .closure body (.pair (.pair .unit
    (.closure (ClosureCode.Caller.affineCode 3) (.base (1, false)))) (.base (4, true)))

#guard summary (artifact tagFalse) 5 == .ok (some (28, false))
#guard artifact tagFalse != artifact (selected 3 4)

/-- The innermost argument shadows a captured scalar of the same type. The
middle closure captures an existing closure; both survive byte reconstruction. -/
def shadowSource : Term Prim [.base, .base] (.arr .base .base) :=
  .lam (.prim .add (.pair (.var (.there (.there .here))) (.var .here)))

def shadowBody : Code Prim (.prod (context [.base, .base]) .base) .base :=
  compile (rawTarget Prim)
    (.prim .add (.pair (.var (.there (.there .here))) (.var .here)))

def shadowed : V (.arr .base .base) :=
  .closure shadowBody (.pair (.pair .unit (.base (7, true))) (.base (9, false)))

theorem shadow_returned :
    execute ClosureCode.Caller.operations 64 (compile (rawTarget Prim) shadowSource)
      (.pair (.pair .unit (.base (7, true))) (.base (9, false))) =
      some (shadowed, .leaf (.create 5)) := rfl

def nested : V (.arr .base .base) :=
  .closure (.comp .apply (.pair .fst .snd)) shadowed

#guard summary (artifact shadowed) 5 == .ok (some (12, true))
#guard summary (artifact nested) 5 == .ok (some (12, true))
#guard summary (artifact shadowed) 5 != .ok (some (14, false))

def badVersion : List UInt8 :=
  [0x43, 0x43, 2] ++ (encodeValue schema (selected 3 4)).bytes

def unknownPrimitive : List UInt8 :=
  [0x43, 0x43, 1] ++
    (tagged 5 (.fork (tagged 12 (.atom 1)) (.atom 1))).bytes

def wrongEnvironment : List UInt8 :=
  [0x43, 0x43, 1] ++
    (tagged 5 (.fork (encodeCode schema body) (.atom 1))).bytes

def rejected (bytes : List UInt8) (maxBytes : Nat := 65536) (depth : Nat := 1024) :
    Option Error :=
  match reload bytes maxBytes depth with
  | .error e => some e
  | .ok _ => none

#guard rejected badVersion == some .version
#guard rejected unknownPrimitive == some .primitive
#guard rejected wrongEnvironment == some .typeMismatch
#guard rejected [0x43, 0x43, 1, 2] == some .malformed
#guard rejected [0x43, 0x43, 1, 0] == some .truncated
#guard rejected ((artifact (selected 3 4)) ++ [0]) == some .trailing
#guard rejected (artifact (selected 3 4)) 1 == some .outOfBounds
#guard rejected (artifact (selected 3 4)) 65536 0 == some .resource

/-- Natural division/modulus and multiply/add each have unit tariff here,
independently of operand bit length. A natural encoder node charges its zero
test, dispatch and (when positive) digit/quotient arithmetic. The decoder
charges dispatch and multiply/add per digit. This is a source-event model,
not an arbitrary-precision bit-cost or machine-time claim. -/
def workModel : WorkModel (Nat × Bool) Prim where
  encodeBase x := 1 + 4 * (encodeNat x.1).height
  decodeBase x := 1 + 3 * (encodeNat x.1).height
  encodePrimitive _ := 1
  decodePrimitive _ := 1

example : (accounting schema shadowed).environmentCells = 6 := rfl
example : (accounting schema nested).environmentCells = 7 := rfl
example : (accounting schema nested).codeCells > (accounting schema shadowed).codeCells := by
  decide

/-- Length remains distinct from work even for this small admitted consumer. -/
example : (workAccounting schema workModel (selected 3 4)).encoding >
    (accounting schema (selected 3 4)).artifactBytes := by
  have := (encodeValue schema (selected 3 4)).byteSize_le_encodeWork
  simp only [WorkAccounting.encoding, workAccounting, accounting]
  omega

example : (workAccounting schema workModel (selected 3 4)).decoding >
    (accounting schema (selected 3 4)).artifactBytes := by
  simp only [WorkAccounting.decoding, workAccounting, accounting]
  omega

end Examples.ClosurePersistence
