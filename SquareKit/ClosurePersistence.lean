import SquareKit.ClosureCode
import SquareKit.Codec

/-! Typed reconstruction of explicit closure trees. The primitive and base
codecs are supplied by a versioned schema; no host function or proof is read
from the tree. Byte framing and concrete admission belong to the consumer. -/
namespace SquareKit.ClosurePersistence
open CategoricalCompiler ClosureCode

attribute [local simp] Except.bind Except.map Except.toOption

@[local simp] private theorem bind_ok {ε α β : Type} (x : α)
    (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

@[local simp] private theorem map_ok {ε α β : Type} (x : α) (f : α → β) :
    f <$> (Except.ok x : Except ε α) = Except.ok (f x) := rfl

/-- A finite wire tree. Sharing is expanded, including repeated code bodies. -/
inductive Tree where
  | atom : UInt8 → Tree
  | fork : Tree → Tree → Tree
  deriving Repr, DecidableEq

def tagged (tag : UInt8) (payload : Tree) : Tree := .fork (.atom tag) payload

inductive Error where
  | version
  | primitive
  | malformed
  | truncated
  | typeMismatch
  | outOfBounds
  | resource
  | trailing
  deriving Repr, DecidableEq

abbrev CodePacket (Prim : Ty → Ty → Type) := Σ a, Σ b, Code Prim a b
abbrev ValuePacket (R : Type) (Prim : Ty → Ty → Type) := Σ a, Value R Prim a
abbrev PrimitivePacket (Prim : Ty → Ty → Type) := Σ a, Σ b, Prim a b

/-- Primitive recovery is exact, including its input and output type indices.
The concrete schema must bind both codecs and the primitive table to a version. -/
structure Schema (R : Type) (Prim : Ty → Ty → Type) where
  base : SquareKit.Codec R Tree
  primitive : SquareKit.Codec (PrimitivePacket Prim) Tree

def encodeType : Ty → Tree
  | .base => .atom 0
  | .unit => .atom 1
  | .prod a b => tagged 2 (.fork (encodeType a) (encodeType b))
  | .sum a b => tagged 3 (.fork (encodeType a) (encodeType b))
  | .arr a b => tagged 4 (.fork (encodeType a) (encodeType b))

def decodeType : Tree → Except Error Ty
  | .atom 0 => .ok .base
  | .atom 1 => .ok .unit
  | .fork (.atom 2) (.fork a b) => return .prod (← decodeType a) (← decodeType b)
  | .fork (.atom 3) (.fork a b) => return .sum (← decodeType a) (← decodeType b)
  | .fork (.atom 4) (.fork a b) => return .arr (← decodeType a) (← decodeType b)
  | _ => .error .malformed

@[simp] theorem decodeType_encodeType (a : Ty) :
    decodeType (encodeType a) = .ok a := by
  induction a <;> simp_all [encodeType, tagged, decodeType]

variable {R : Type} {Prim : Ty → Ty → Type}

def encodeCode (s : Schema R Prim) : {a b : Ty} → Code Prim a b → Tree
  | a, _, .ident => tagged 0 (encodeType a)
  | _, _, .comp g f => tagged 1 (.fork (encodeCode s g) (encodeCode s f))
  | a, _, .terminal => tagged 2 (encodeType a)
  | _, _, @Code.fst _ a b => tagged 3 (.fork (encodeType a) (encodeType b))
  | _, _, @Code.snd _ a b => tagged 4 (.fork (encodeType a) (encodeType b))
  | _, _, .pair f g => tagged 5 (.fork (encodeCode s f) (encodeCode s g))
  | _, _, .curry f => tagged 6 (encodeCode s f)
  | _, _, @Code.apply _ a b => tagged 7 (.fork (encodeType a) (encodeType b))
  | _, _, @Code.inl _ a b => tagged 8 (.fork (encodeType a) (encodeType b))
  | _, _, @Code.inr _ b a => tagged 9 (.fork (encodeType a) (encodeType b))
  | _, _, .copair f g => tagged 10 (.fork (encodeCode s f) (encodeCode s g))
  | _, _, @Code.dist _ a b c =>
      tagged 11 (.fork (encodeType a) (.fork (encodeType b) (encodeType c)))
  | a, b, .primitive p => tagged 12 (s.primitive.encode ⟨a, b, p⟩)

def compose (g f : CodePacket Prim) : Except Error (CodePacket Prim) :=
  match g, f with
  | ⟨b, c, g⟩, ⟨a, b', f⟩ =>
      if h : b' = b then .ok ⟨a, c, .comp g (h ▸ f)⟩ else .error .typeMismatch

def pairCode (f g : CodePacket Prim) : Except Error (CodePacket Prim) :=
  match f, g with
  | ⟨a, b, f⟩, ⟨a', c, g⟩ =>
      if h : a' = a then .ok ⟨a, .prod b c, .pair f (h ▸ g)⟩
      else .error .typeMismatch

def curryCode : CodePacket Prim → Except Error (CodePacket Prim)
  | ⟨.prod a b, c, f⟩ => .ok ⟨a, .arr b c, .curry f⟩
  | _ => .error .typeMismatch

def copairCode (f g : CodePacket Prim) : Except Error (CodePacket Prim) :=
  match f, g with
  | ⟨a, c, f⟩, ⟨b, c', g⟩ =>
      if h : c' = c then .ok ⟨.sum a b, c, .copair f (h ▸ g)⟩
      else .error .typeMismatch

def decodeCode (s : Schema R Prim) : Tree → Except Error (CodePacket Prim)
  | .fork (.atom 0) a => do
      let a ← decodeType a
      return ⟨a, a, .ident⟩
  | .fork (.atom 1) (.fork g f) => do
      compose (← decodeCode s g) (← decodeCode s f)
  | .fork (.atom 2) a => do
      let a ← decodeType a
      return ⟨a, .unit, .terminal⟩
  | .fork (.atom 3) (.fork a b) => do
      let a ← decodeType a
      let b ← decodeType b
      return ⟨.prod a b, a, .fst⟩
  | .fork (.atom 4) (.fork a b) => do
      let a ← decodeType a
      let b ← decodeType b
      return ⟨.prod a b, b, .snd⟩
  | .fork (.atom 5) (.fork f g) => do
      pairCode (← decodeCode s f) (← decodeCode s g)
  | .fork (.atom 6) f => do
      curryCode (← decodeCode s f)
  | .fork (.atom 7) (.fork a b) => do
      let a ← decodeType a
      let b ← decodeType b
      return ⟨.prod (.arr a b) a, b, .apply⟩
  | .fork (.atom 8) (.fork a b) => do
      let a ← decodeType a
      let b ← decodeType b
      return ⟨a, .sum a b, .inl⟩
  | .fork (.atom 9) (.fork a b) => do
      let a ← decodeType a
      let b ← decodeType b
      return ⟨b, .sum a b, .inr⟩
  | .fork (.atom 10) (.fork f g) => do
      copairCode (← decodeCode s f) (← decodeCode s g)
  | .fork (.atom 11) (.fork a (.fork b c)) => do
      let a ← decodeType a
      let b ← decodeType b
      let c ← decodeType c
      return ⟨.prod a (.sum b c), .sum (.prod a b) (.prod a c), .dist⟩
  | .fork (.atom 12) p =>
      match s.primitive.decode p with
      | some ⟨a, b, p⟩ => .ok ⟨a, b, .primitive p⟩
      | none => .error .primitive
  | _ => .error .malformed

/-- All code constructors recover, not only code produced by compilation. -/
@[simp] theorem decodeCode_encodeCode (s : Schema R Prim) (c : Code Prim a b) :
    decodeCode s (encodeCode s c) = .ok ⟨a, b, c⟩ := by
  induction c <;>
    simp_all [encodeCode, tagged, decodeCode, compose, pairCode, curryCode,
      copairCode, s.primitive.roundtrip]

def encodeValue (s : Schema R Prim) : {a : Ty} → Value R Prim a → Tree
  | _, .base x => tagged 0 (s.base.encode x)
  | _, .unit => .atom 1
  | _, .pair x y => tagged 2 (.fork (encodeValue s x) (encodeValue s y))
  | .sum _ b, .inl x => tagged 3 (.fork (encodeType b) (encodeValue s x))
  | .sum a _, .inr x => tagged 4 (.fork (encodeType a) (encodeValue s x))
  | _, .closure body env => tagged 5 (.fork (encodeCode s body) (encodeValue s env))

def close (body : CodePacket Prim) (env : ValuePacket R Prim) :
    Except Error (ValuePacket R Prim) :=
  match body, env with
  | ⟨.prod e a, b, body⟩, ⟨e', env⟩ =>
      if h : e' = e then .ok ⟨.arr a b, .closure body (h ▸ env)⟩
      else .error .typeMismatch
  | _, _ => .error .typeMismatch

def decodeValue (s : Schema R Prim) : Tree → Except Error (ValuePacket R Prim)
  | .fork (.atom 0) x =>
      match s.base.decode x with
      | some x => .ok ⟨.base, .base x⟩
      | none => .error .malformed
  | .atom 1 => .ok ⟨.unit, .unit⟩
  | .fork (.atom 2) (.fork x y) => do
      let ⟨a, x⟩ ← decodeValue s x
      let ⟨b, y⟩ ← decodeValue s y
      return ⟨.prod a b, .pair x y⟩
  | .fork (.atom 3) (.fork b x) => do
      let b ← decodeType b
      let ⟨a, x⟩ ← decodeValue s x
      return ⟨.sum a b, .inl x⟩
  | .fork (.atom 4) (.fork a x) => do
      let a ← decodeType a
      let ⟨b, x⟩ ← decodeValue s x
      return ⟨.sum a b, .inr x⟩
  | .fork (.atom 5) (.fork body env) => do
      close (← decodeCode s body) (← decodeValue s env)
  | _ => .error .malformed

/-- Recovery includes the outer type, every existential environment type,
the full selected code, and all captured runtime values and their order. -/
@[simp] theorem decodeValue_encodeValue (s : Schema R Prim) (v : Value R Prim a) :
    decodeValue s (encodeValue s v) = .ok ⟨a, v⟩ := by
  induction v <;>
    simp_all [encodeValue, tagged, decodeValue, close, s.base.roundtrip]

def valueCodec (s : Schema R Prim) : SquareKit.Codec (ValuePacket R Prim) Tree where
  encode v := encodeValue s v.2
  decode t := (decodeValue s t).toOption
  roundtrip := by
    rintro ⟨a, v⟩
    simp

/-- Recovering an expected type uses decidable equality and checked transport. -/
def expect (a : Ty) (v : ValuePacket R Prim) : Except Error (Value R Prim a) :=
  if h : v.1 = a then .ok (h ▸ v.2) else .error .typeMismatch

def reloadTree (s : Schema R Prim) (a : Ty) (t : Tree) :
    Except Error (Value R Prim a) := do
  expect a (← decodeValue s t)

@[simp] theorem reloadTree_encodeValue (s : Schema R Prim) (v : Value R Prim a) :
    reloadTree s a (encodeValue s v) = .ok v := by
  simp [reloadTree, expect]

/-- Exact selected execution, including its trace, follows from reconstruction.
This equality does not identify independently chosen runtime representations. -/
theorem reloadTree_invoke (s : Schema R Prim) (P : Operations R Prim)
    (f : Value R Prim (.arr a b)) (x : Value R Prim a) (fuel : Nat) :
    (reloadTree s (.arr a b) (encodeValue s f)).map
      (fun g => execute P fuel .apply (.pair g x)) =
      .ok (execute P fuel .apply (.pair f x)) := by
  simp

namespace Tree

def height : Tree → Nat
  | .atom _ => 1
  | .fork l r => max l.height r.height + 1

def cells : Tree → Nat
  | .atom _ => 1
  | .fork l r => 1 + l.cells + r.cells

/-- Prefix grammar: an atom is `0,payload`; a fork is `1,left,right`.
All octet payloads are supported; no host byte order is used. -/
def bytes : Tree → List UInt8
  | .atom b => [0, b]
  | .fork l r => 1 :: (l.bytes ++ r.bytes)

def byteSize : Tree → Nat
  | .atom _ => 2
  | .fork l r => 1 + l.byteSize + r.byteSize

/-- Cons-cell work of `bytes`, charging each produced or append-copied cons.
This includes repeated left-prefix copying at nested forks. -/
def encodeWork : Tree → Nat
  | .atom _ => 2
  | .fork l r => 1 + l.encodeWork + r.encodeWork + l.byteSize

/-- Parser model: one dispatch per tree node and one read per payload octet.
Typed reconstruction and type equality checks are accounted separately. -/
def parseWork : Tree → Nat
  | .atom _ => 2
  | .fork l r => 1 + l.parseWork + r.parseWork

@[simp] theorem bytes_length (t : Tree) : t.bytes.length = t.byteSize := by
  induction t <;> simp_all [bytes, byteSize, Nat.add_assoc, Nat.add_comm]

theorem height_le_byteSize (t : Tree) : t.height ≤ t.byteSize := by
  induction t <;> simp_all [height, byteSize]; omega

theorem parseWork_eq_byteSize (t : Tree) : t.parseWork = t.byteSize := by
  induction t <;> simp_all [parseWork, byteSize]

theorem byteSize_le_encodeWork (t : Tree) : t.byteSize ≤ t.encodeWork := by
  induction t <;> simp_all [byteSize, encodeWork]; omega

/-- Depth-limited rejecting parser. The byte bound is checked by its caller.
The depth budget is not an execution fuel budget. -/
def read : Nat → List UInt8 → Except Error (Tree × List UInt8)
  | 0, _ => .error .resource
  | _ + 1, [] => .error .truncated
  | _ + 1, [0] => .error .truncated
  | _ + 1, 0 :: b :: rest => .ok (.atom b, rest)
  | n + 1, 1 :: rest => do
      let (l, rest) ← read n rest
      let (r, rest) ← read n rest
      return (.fork l r, rest)
  | _ + 1, _ => .error .malformed

/-- Arbitrary suffix recovery prevents a same-prefix or truncated-input claim
from standing in for actual parsing. -/
theorem read_bytes (t : Tree) (n : Nat) (h : t.height ≤ n) (suffix : List UInt8) :
    read n (t.bytes ++ suffix) = .ok (t, suffix) := by
  induction t generalizing n suffix with
  | atom b =>
      cases n with
      | zero => simp [height] at h
      | succ n => rfl
  | fork l r ihl ihr =>
      cases n with
      | zero => simp [height] at h
      | succ n =>
          have hl : l.height ≤ n := by simp only [height] at h; omega
          have hr : r.height ≤ n := by simp only [height] at h; omega
          simp [bytes, List.append_assoc, read, ihl n hl, ihr n hr]

def decode (maxBytes depth : Nat) (input : List UInt8) : Except Error Tree :=
  if input.length ≤ maxBytes then do
    let (t, rest) ← read depth input
    if rest = [] then return t else .error .trailing
  else .error .outOfBounds

theorem decode_bytes (t : Tree) (maxBytes depth : Nat)
    (hb : t.byteSize ≤ maxBytes) (hd : t.height ≤ depth) :
    decode maxBytes depth t.bytes = .ok t := by
  have hr := read_bytes t depth hd []
  simp only [List.append_nil] at hr
  simp [decode, hb, hr]
  rfl

/-- The unbounded codec chooses finite limits from the input's byte length.
Callers handling untrusted transport use `decode` with their own smaller limits. -/
def codec : SquareKit.Codec Tree (List UInt8) where
  encode := bytes
  decode input := (decode input.length input.length input).toOption
  roundtrip t := by
    simp only [bytes_length]
    rw [decode_bytes t _ _ (Nat.le_refl _) t.height_le_byteSize]
    rfl

end Tree

/-- Archive encoding carries the version of the entire schema, not a host
primitive lookup address. The concrete consumer fixes that version and table. -/
def save (s : Schema R Prim) (version : UInt8) (v : Value R Prim a) : List UInt8 :=
  [0x43, 0x43, version] ++ (encodeValue s v).bytes

def load (s : Schema R Prim) (version : UInt8) (a : Ty)
    (maxBytes depth : Nat) (input : List UInt8) : Except Error (Value R Prim a) :=
  if input.length ≤ maxBytes then
    match input with
    | 0x43 :: 0x43 :: found :: payload =>
        if found = version then do
          reloadTree s a (← Tree.decode maxBytes depth payload)
        else .error .version
    | [] | [_] | [_, _] => .error .truncated
    | _ => .error .malformed
  else .error .outOfBounds

/-- Universal byte recovery under explicit transport-size and parsing-depth
limits. Neither limit restricts which finite closures have an encoding. -/
theorem load_save (s : Schema R Prim) (version : UInt8) (v : Value R Prim a)
    (maxBytes depth : Nat)
    (hb : 3 + (encodeValue s v).byteSize ≤ maxBytes)
    (hd : (encodeValue s v).height ≤ depth) :
    load s version a maxBytes depth (save s version v) = .ok v := by
  have hp : (encodeValue s v).byteSize ≤ maxBytes := by omega
  have hb' : (encodeValue s v).byteSize + 1 + 1 + 1 ≤ maxBytes := by omega
  simp [load, save, hb', Tree.decode_bytes _ _ _ hp hd]

/-- Every value of the admitted indexed family has a total encoder and an exact
rejecting decoder. Input-derived limits suffice for recovery; the bounded IO
consumer uses `load` with explicit smaller limits instead. -/
def codec (s : Schema R Prim) (version : UInt8) (a : Ty) :
    SquareKit.Codec (Value R Prim a) (List UInt8) where
  encode := save s version
  decode input := (load s version a input.length input.length input).toOption
  roundtrip v := by
    have len : (save s version v).length = 3 + (encodeValue s v).byteSize := by
      simp [save]; omega
    have hd : (encodeValue s v).height ≤ (save s version v).length := by
      have := (encodeValue s v).height_le_byteSize
      omega
    rw [load_save s version v _ _ (by omega) hd]
    rfl

theorem load_save_invoke (s : Schema R Prim) (version : UInt8)
    (P : Operations R Prim) (f : Value R Prim (.arr a b)) (x : Value R Prim a)
    (maxBytes depth fuel : Nat)
    (hb : 3 + (encodeValue s f).byteSize ≤ maxBytes)
    (hd : (encodeValue s f).height ≤ depth) :
    (load s version (.arr a b) maxBytes depth (save s version f)).map
      (fun g => execute P fuel .apply (.pair g x)) =
      .ok (execute P fuel .apply (.pair f x)) := by
  rw [load_save s version f maxBytes depth hb hd]
  rfl

/-- Decoded semantic preservation is a separate consequence of primitive
correctness and the operational derivation, after exact byte recovery. -/
theorem invocation_sound {S : Type} {P : Operations R Prim} {decode : R → S}
    {meaning : {a b : Ty} → Prim a b → Val S a → Val S b}
    (hc : Correct P decode meaning)
    (f : Value R Prim (.arr a b)) (x : Value R Prim a)
    {y : Value R Prim b} {tr : Trace}
    (h : Executes P .apply (.pair f x) y tr) :
    y.decode decode meaning = f.decode decode meaning (x.decode decode meaning) :=
  h.sound hc

theorem invocation_total {P : Operations R Prim} (ht : Total P)
    (f : Value R Prim (.arr a b)) (x : Value R Prim a) :
    ∃ y tr, ∀ fuel, tr.height ≤ fuel →
      execute P fuel .apply (.pair f x) = some (y, tr) := by
  obtain ⟨y, tr, h, _⟩ :=
    code_total ht Code.apply (.pair f x) (value_reducible ht (.pair f x))
  exact ⟨y, tr, h.complete⟩

/-- Every compiled returned closure has a finite recoverable artifact. Semantic
agreement is obtained from the existing compiler simulation with its explicit
primitive hypotheses, not from a proof field in the artifact. -/
theorem compile_save_reload (s : Schema R Prim) (version : UInt8)
    {S : Type} {P : Operations R Prim} {decode : R → S}
    {meaning : {a b : Ty} → Prim a b → Val S a → Val S b}
    (hc : Correct P decode meaning) (ht : Total P)
    (t : Term Prim Γ (.arr a b)) (env : Value R Prim (context Γ)) :
    ∃ f tr,
      (∀ fuel, tr.height ≤ fuel →
        execute P fuel (compile (rawTarget Prim) t) env = some (f, tr)) ∧
      load s version (.arr a b) (3 + (encodeValue s f).byteSize)
        (encodeValue s f).height (save s version f) = .ok f ∧
      f.decode decode meaning = eval meaning t (env.decode decode meaning) := by
  obtain ⟨f, tr, run, semantic⟩ := compile_simulation hc ht t env
  exact ⟨f, tr, run, load_save s version f _ _ (Nat.le_refl _) (Nat.le_refl _),
    semantic⟩

def codeCells : Code Prim a b → Nat
  | .comp g f | .pair g f | .copair g f => 1 + codeCells g + codeCells f
  | .curry f => 1 + codeCells f
  | _ => 1

/-- Code storage in a fully expanded closure tree, including captured closures.
Environment cells are already measured by `ClosureCode.Value.cells`. -/
def storedCodeCells : Value R Prim a → Nat
  | .base _ | .unit => 0
  | .pair x y => storedCodeCells x + storedCodeCells y
  | .inl x | .inr x => storedCodeCells x
  | .closure body env => codeCells body + storedCodeCells env

structure Accounting where
  artifactBytes : Nat
  encodingConsWork : Nat
  parsingWork : Nat
  environmentCells : Nat
  codeCells : Nat
  deriving Repr

/-- The byte-stage tariffs exclude typed reconstruction, base/primitive codec
work, integer arithmetic, transport and execution. They are not time bounds. -/
def accounting (s : Schema R Prim) (v : Value R Prim a) : Accounting where
  artifactBytes := 3 + (encodeValue s v).byteSize
  encodingConsWork := 6 + (encodeValue s v).encodeWork
  parsingWork := 3 + (encodeValue s v).parseWork
  environmentCells := v.cells
  codeCells := storedCodeCells v

theorem accounting_bytes (s : Schema R Prim) (version : UInt8) (v : Value R Prim a) :
    (save s version v).length = (accounting s v).artifactBytes := by
  simp [save, accounting]; omega

/-- Structural source-event tariff for successful canonical artifacts. A type
node, code/value dispatch, bound check and header octet check each cost one.
Successful equality checks visit both equal types in lockstep, charging one per
type node. Callback work is supplied separately; this is not a bit-cost model
for arbitrary-precision arithmetic or a machine-allocation model. -/
structure WorkModel (R : Type) (Prim : Ty → Ty → Type) where
  encodeBase : R → Nat
  decodeBase : R → Nat
  encodePrimitive : {a b : Ty} → Prim a b → Nat
  decodePrimitive : {a b : Ty} → Prim a b → Nat

def typeCells : Ty → Nat
  | .base | .unit => 1
  | .prod a b | .sum a b | .arr a b => 1 + typeCells a + typeCells b

/-- Schema traversal, excluding the subsequent tree-to-bytes stage. The Boolean
selects writing versus reading; reading includes successful index comparisons. -/
def codeWork (m : WorkModel R Prim) (reading : Bool) : {a b : Ty} → Code Prim a b → Nat
  | a, _, .ident => 1 + typeCells a
  | _, _, @Code.comp _ b _ _ g f =>
      1 + codeWork m reading g + codeWork m reading f + if reading then typeCells b else 0
  | a, _, .terminal => 1 + typeCells a
  | _, _, @Code.fst _ a b | _, _, @Code.snd _ a b =>
      1 + typeCells a + typeCells b
  | a, _, .pair f g =>
      1 + codeWork m reading f + codeWork m reading g + if reading then typeCells a else 0
  | _, _, .curry f => 1 + codeWork m reading f
  | _, _, @Code.apply _ a b | _, _, @Code.inl _ a b | _, _, @Code.inr _ b a =>
      1 + typeCells a + typeCells b
  | _, c, .copair f g =>
      1 + codeWork m reading f + codeWork m reading g + if reading then typeCells c else 0
  | _, _, @Code.dist _ a b c => 1 + typeCells a + typeCells b + typeCells c
  | _, _, .primitive p => 1 + if reading then m.decodePrimitive p else m.encodePrimitive p

def valueWork (m : WorkModel R Prim) (reading : Bool) : {a : Ty} → Value R Prim a → Nat
  | _, .base x => 1 + if reading then m.decodeBase x else m.encodeBase x
  | _, .unit => 1
  | _, .pair x y => 1 + valueWork m reading x + valueWork m reading y
  | .sum _ b, .inl x => 1 + typeCells b + valueWork m reading x
  | .sum a _, .inr x => 1 + typeCells a + valueWork m reading x
  | _, @Value.closure _ _ e _ _ body env =>
      1 + codeWork m reading body + valueWork m reading env +
        if reading then typeCells e else 0

structure WorkAccounting where
  schemaEncoding : Nat
  byteEncoding : Nat
  lengthAndHeaderChecks : Nat
  byteDecoding : Nat
  schemaDecoding : Nat
  resultTypeCheck : Nat
  deriving Repr

def WorkAccounting.encoding (w : WorkAccounting) := w.schemaEncoding + w.byteEncoding
def WorkAccounting.decoding (w : WorkAccounting) :=
  w.lengthAndHeaderChecks + w.byteDecoding + w.schemaDecoding + w.resultTypeCheck

/-- Complete stage accounting in `WorkModel` for successful canonical bytes.
Both list-length traversals in `load`/`Tree.decode` are charged. Primitive/base
callback tariffs must describe the concrete supplied codecs. Error-path work and
external IO are not covered by this successful-recovery tariff. -/
def workAccounting (s : Schema R Prim) (m : WorkModel R Prim) (v : Value R Prim a) :
    WorkAccounting where
  schemaEncoding := valueWork m false v
  byteEncoding := 6 + (encodeValue s v).encodeWork
  lengthAndHeaderChecks := (3 + (encodeValue s v).byteSize) +
    (encodeValue s v).byteSize + 2 + 3 + 1
  byteDecoding := (encodeValue s v).parseWork
  schemaDecoding := valueWork m true v
  resultTypeCheck := 1 + typeCells a

end SquareKit.ClosurePersistence
