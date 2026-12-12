import Applications.Circuits.Affine
import Applications.Progress.Reactive

/-! Original declarations, typed affine terms and finite evidence for a compressed machine. -/
namespace Examples.AffineEvidence
open Applications.Circuits Applications.Circuits.Affine FirstOrderCompiler
open Progress.Feedback

abbrev State := R × R
abbrev Input := Fin 4

def D (q : R) : State := (q, 3*q)
def E (s : State) := s.1
def repeated (q : R) : State := (q, q+q+q)
def source (s : State) (d : R) : R × State :=
  let y := s.2 + 3*d
  (y, s.1 + d, y)

theorem recover (q) : E (D q) = q := rfl
theorem invariant (s) : D (E s) = s ↔ s.2 = 3*s.1 := by
  cases s
  simp [D, E, eq_comm]

def input (d : Input) : R := BitVec.ofNat 4 d.val

def parseInput (n : Nat) : Option Input := if h : n < 4 then some ⟨n,h⟩ else none

abbrev pairTy := Ty.prod .base .base
abbrev unary := [Ty.base]
abbrev binary := [Ty.base, Ty.base]

def decoder : Term Op unary pairTy :=
  .pair (.var .here) (.prim (.scale 3) (.var .here))

def initial : Term Op [] pairTy :=
  .pair (.prim (.lit 0) .unit) (.prim (.lit 0) .unit)

def original : Term Op [.base, pairTy] (.prod .base pairTy) :=
  .letE (.prim .plus (.pair (.snd (.var (.there .here))) (.prim (.scale 3) (.var .here))))
    (.pair (.var .here) (.pair
      (.prim .plus (.pair (.fst (.var (.there (.there .here)))) (.var (.there .here))))
      (.var .here)))

def body (k : Fin 16) : Term Op binary pairTy :=
  .letE (.prim .plus (.pair (.var (.there .here)) (.var .here)))
    (.pair (.prim (.scale k) (.var .here)) (.var .here))

theorem pure_source (q : R) : D q = eval meaning decoder ((),q) := rfl
theorem alternate (q : R) : repeated q = eval meaning decoder ((),q) := by
  rw [← pure_source]
  revert q
  decide

theorem source_step (s d) : source s d = eval meaning original (((),s),d) := rfl
theorem source_seed : ((0,0) : State) = eval meaning initial () := rfl

abbrev Code (Γ : Ctx) (a : Ty) := Circuit (layout (context Γ)) (layout a)

def runCode (c : Code Γ a) (ρ : Val R (context Γ)) : Val R a :=
  (wires a).symm (c.execute (wires (context Γ) ρ))

structure Artifact where
  pureCode : Code unary pairTy
  seed : Code [] .base
  step : Code binary pairTy

def compiled (k : Fin 16) : Artifact :=
  ⟨compile target decoder, compile target (.prim (.lit 0) .unit), compile target (body k)⟩

def Artifact.decode (a : Artifact) (q : R) : State :=
  runCode (Γ := unary) (a := pairTy) a.pureCode ((),q)

def Artifact.start (a : Artifact) : R := runCode (Γ := []) (a := .base) a.seed ()

def Artifact.tick (a : Artifact) (q : R) (d : Input) : R × R :=
  runCode (Γ := binary) (a := pairTy) a.step (((),q),input d)

theorem decode_compiled (k q) : (compiled k).decode q = D q :=
  (execute_compile decoder ((),q)).trans (pure_source q).symm

theorem start_compiled (k) : (compiled k).start = 0 :=
  execute_compile (Γ := []) (.prim (.lit 0) .unit) ()

theorem tick_compiled (k q d) : (compiled k).tick q d =
    (BitVec.ofInt 4 k.val * (q + input d), q + input d) :=
  execute_compile (body k) (((),q),input d)

structure Admission (f : R → State) (a : Artifact) : Prop where
  pure_ok : ∀ q, a.decode q = f q
  init_ok : D a.start = (0,0)
  step_ok : ∀ q d, source (D q) (input d) = ((a.tick q d).1, D (a.tick q d).2)

theorem traces {f a} (h : Admission f a) (ds : List Input) :
    List.Forall₂ Eq (run (fun s d => source s (input d)) (0,0) ds).1
      (run a.tick a.start ds).1 ∧
    (run (fun s d => source s (input d)) (0,0) ds).2 = D (run a.tick a.start ds).2 := by
  have same : List.Forall₂ Eq ds ds := by
    induction ds with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  apply run_related _ _ Eq (fun s q => s = D q) Eq _ same h.init_ok.symm
  intro d d' s q hd hs
  subst d' s
  rw [h.step_ok]
  exact ⟨rfl,rfl⟩

def Corresponds (f : R → State) := ∀ q, f q = eval meaning decoder ((),q)

theorem native {f} (hf : Corresponds f) : Admission f (compiled 3) where
  pure_ok q := (decode_compiled 3 q).trans ((pure_source q).trans (hf q).symm)
  init_ok := by rw [start_compiled]; rfl
  step_ok q d := by
    rw [tick_compiled]
    change (3*q + 3*input d, q + input d, 3*q + 3*input d) =
      (3*(q + input d), q + input d, 3*(q + input d))
    rw [BitVec.mul_add]

structure Table where
  outputs : R → Option State
  rows : R → Option State

def localCheck (a : Artifact) (s : State) (q : R) (d : Input) : Bool :=
  decide (source s (input d) = ((a.tick q d).1, D (a.tick q d).2))

def check (a : Artifact) (t : Table) : Bool :=
  decide (D a.start = (0,0)) &&
  decide (∀ q : R, t.outputs q = some (eval meaning decoder ((),q)) ∧
    t.outputs q = some (a.decode q) ∧ t.rows q = some (D q) ∧
    ∀ d : Input, localCheck a (D q) q d = true)

theorem checked {f a t} (hf : Corresponds f) (h : check a t = true) : Admission f a := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, localCheck] at h
  refine ⟨fun q => ?_, h.1, fun q => (h.2 q).2.2.2⟩
  rw [hf]
  exact Option.some.inj ((h.2 q).2.1.symm.trans (h.2 q).1)

def data : List State :=
  [(0,0),(1,3),(2,6),(3,9),(4,12),(5,15),(6,2),(7,5),
   (8,8),(9,11),(10,14),(11,1),(12,4),(13,7),(14,10),(15,13)]

def table : Table := ⟨fun q => data[q.toNat]?, fun q => data[q.toNat]?⟩

theorem accepted : check (compiled 3) table = true := by
  simp only [check, localCheck, Bool.and_eq_true, decide_eq_true_eq,
    start_compiled, decode_compiled, tick_compiled]
  decide

/-- A source receipt binds the actual declarations, including the selected converters. -/
structure Request where
  program : R → State
  seed : State
  step : State → R → R × State
  encoder : State → R
  decoderFn : R → State

structure Bound (r : Request) : Prop where
  program : Corresponds r.program
  seed : r.seed = eval meaning initial ()
  step : ∀ s (d : Input), r.step s (input d) = eval meaning original (((),s),input d)
  encoder : r.encoder = E
  decoderFn : r.decoderFn = D

def request (f : R → State) : Request := ⟨f, (0,0), source, E, D⟩

theorem bindSource {f} (hf : Corresponds f) : Bound (request f) :=
  ⟨hf, source_seed, fun s d => source_step s (input d), rfl, rfl⟩

structure Receipt (r : Request) (a : Artifact) : Prop where
  binding : Bound r
  evidence : Admission r.program a

theorem nativeReceipt {r} (h : Bound r) : Receipt r (compiled 3) := ⟨h, native h.program⟩

theorem finiteReceipt {r a t} (h : Bound r) (ok : check a t = true) : Receipt r a :=
  ⟨h, checked h.program ok⟩

theorem Receipt.run_ok {r a} (h : Receipt r a) (ds : List Input) :
    List.Forall₂ Eq (run (fun s d => r.step s (input d)) r.seed ds).1
      (run a.tick a.start ds).1 ∧
    (run (fun s d => r.step s (input d)) r.seed ds).2 =
      r.decoderFn (run a.tick a.start ds).2 := by
  have hs : (fun s d => r.step s (input d)) = (fun s d => source s (input d)) := funext fun s => funext fun d =>
    (h.binding.step s d).trans (source_step s (input d)).symm
  rw [hs, h.binding.seed, ← source_seed, h.binding.decoderFn]
  exact traces h.evidence ds

example : Receipt (request D) (compiled 3) := nativeReceipt (bindSource pure_source)
example : Receipt (request D) (compiled 3) := finiteReceipt (bindSource pure_source) accepted
example : Receipt (request repeated) (compiled 3) := nativeReceipt (bindSource alternate)
example : Receipt (request repeated) (compiled 3) := finiteReceipt (bindSource alternate) accepted

example : run (fun s d => source s (input d)) (0,0) [3,3] = ([9,2], (6,2)) := by decide
example : D 15 = (15,13) := by decide
example : parseInput 16 = none := by decide
example : reduce .base 0 = reduce .base 16 ∧ (0 : Int) ≠ 16 := by decide
example : (3 * 3 : R).toNat ≠ (3 * 3 : BitVec 3).toNat := by decide
example : D (E (0,1)) ≠ (0,1) := by decide

example : ¬ Corresponds (fun q => (q, 5*q)) := by
  intro h
  exact (by decide : ((1,5*1) : State) ≠ D 1) ((h 1).trans (pure_source 1).symm)

example : ¬ Bound { request D with seed := (0,1) } := by
  intro h
  exact (by decide : ((0,1) : State) ≠ (0,0)) (h.seed.trans source_seed.symm)

example : ¬ Bound { request D with encoder := fun _ => 0 } := by
  intro h
  exact (by decide : (0 : R) ≠ 1) (congrFun h.encoder (D 1))

example : ¬ Bound { request D with decoderFn := fun q => (q, 5*q) } := by
  intro h
  exact (by decide : ((1,5*1) : State) ≠ D 1) (congrFun h.decoderFn 1)

example : source (0,1) 0 ≠ source (0,0) 1 := by decide

example : check (compiled 2) table = false := by
  simp only [check, localCheck, start_compiled, decode_compiled, tick_compiled]
  decide

example : check (compiled 3) {table with rows := fun q => if q = 15 then none else table.rows q} = false := by
  simp only [check, localCheck, start_compiled, decode_compiled, tick_compiled]
  decide

example : check (compiled 3) {table with outputs := fun _ => some (0,0)} = false := by
  simp only [check, localCheck, start_compiled, decode_compiled, tick_compiled]
  decide

/-- Fallback retains the two registers and compiles the original update. -/
def baseline (s : State) (d : Input) : R × State :=
  runCode (Γ := [.base, pairTy]) (a := .prod .base pairTy)
    (compile target original) (((),s),input d)

theorem baseline_correct (s d) : baseline s d = source s (input d) :=
  (execute_compile original (((),s),input d)).trans (source_step _ _).symm

theorem baseline_seed :
    runCode (Γ := []) (a := pairTy) (compile target initial) () = (0,0) :=
  (execute_compile initial ()).trans source_seed.symm

theorem wrong_artifact : ¬ Admission D (compiled 2) := by
  intro h
  have bad := h.step_ok 0 1
  rw [tick_compiled] at bad
  exact (by decide : (3 : R) ≠ 2) (congrArg Prod.fst bad)

example : ¬ Bound {request D with step := fun s d => source (s.1,d) s.2} := by
  intro h
  exact (by decide : source (0,0) 1 ≠ source (0,1) 0)
    ((h.step (0,1) 0).trans (source_step _ _).symm)

/-- A failed or absent optimization certificate leaves the original program available. -/
inductive Diagnosis where
  | missingEvidence | badSeed | badOutputs | badRows | badStep | accepted
  deriving DecidableEq

def diagnose (a : Artifact) : Option Table → Diagnosis
  | none => .missingEvidence
  | some t =>
    if D a.start ≠ (0,0) then .badSeed
    else if ¬ ∀ q, t.outputs q = some (eval meaning decoder ((),q)) ∧
        t.outputs q = some (a.decode q) then .badOutputs
    else if ¬ ∀ q, t.rows q = some (D q) then .badRows
    else if check a t then .accepted else .badStep

theorem diagnose_sound {a t} (h : diagnose a (some t) = .accepted) : check a t = true := by
  simp only [diagnose] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · assumption
  contradiction

example : diagnose (compiled 3) none = .missingEvidence := rfl

def altered : Op a b → Val R a → Val R b
  | .scale _, x => x
  | .lit k, _ => BitVec.ofInt 4 k
  | .plus, (x,y) => x+y

example : eval altered decoder ((),1) ≠ D 1 := by decide

/-- This circuit implements the selected word decoder, including its second component. -/
theorem decoded_wires (q : R) :
    (compiled 3).pureCode.execute ((), Words.encode q) =
      (Words.encode q, Words.encode (3*q)) := by
  exact (wires pairTy).symm.injective
    ((decode_compiled 3 q).trans ((wires pairTy).symm_apply_apply (D q)).symm)


theorem encoder_integer (x y : Int) :
    E (reduce pairTy (x,y)) = reduce .base x := rfl

theorem encoder_wires (s : State) :
    (wires pairTy s).1 = Words.encode (E s) := rfl

example : runCode (Γ := unary) (a := pairTy) (compile target decoder) ((),15) = (15,13) :=
  (integer_compile decoder ((),15)).trans (by decide)

def plusOne : Term Op unary .base := .prim .plus (.pair (.var .here) (.prim (.lit 1) .unit))

example (q : R) :
    runCode (Γ := unary) (a := pairTy)
      (compile target ((body 3).subst (Term.single plusOne))) ((),q) =
        (3*(q+(q+1)), q+(q+1)) :=
  execute_subst (body 3) (Term.single plusOne) (((),q),q+1) ((),q)
    (fun v => by cases v <;> rfl)

def restrictedStep (s : State) (d : R) :=
  if d = 4 then (0,s) else source s d

example : restrictedStep (0,0) 4 ≠ source (0,0) 4 := by decide

example : Bound {request D with step := restrictedStep} := by
  refine ⟨pure_source, source_seed, ?_, rfl, rfl⟩
  intro s d
  have hd : ∀ i : Input, input i ≠ 4 := by decide
  exact (ite_eq_right (hd d)).trans (source_step s (input d))

def executeInputs {r a} (_ : Receipt r a) (xs : List Nat) : Option (List R × R) := do
  let ds ← xs.mapM parseInput
  return run a.tick a.start ds

theorem twoSteps {a} (h : Receipt (request D) a) :
    executeInputs h [3,3] = some ([9,2],6) ∧
    D (run a.tick a.start [3,3]).2 = (6,2) := by
  have result := h.run_ok [3,3]
  rw [List.forall₂_eq_eq_eq] at result
  have outputs : [9,2] = (run a.tick a.start [3,3]).1 := result.1
  have state : (6,2) = D (run a.tick a.start [3,3]).2 := result.2
  have final := congrArg E state
  rw [recover] at final
  refine ⟨?_, state.symm⟩
  change some (run a.tick a.start [3,3]) = _
  exact congrArg some (Prod.ext outputs.symm final.symm)

example : executeInputs (nativeReceipt (bindSource pure_source)) [3,3] = some ([9,2],6) :=
  (twoSteps (nativeReceipt (bindSource pure_source))).1

example : executeInputs (finiteReceipt (bindSource pure_source) accepted) [3,3] =
    some ([9,2],6) := (twoSteps (finiteReceipt (bindSource pure_source) accepted)).1

example {r a} (h : Receipt r a) : executeInputs h [16] = none := rfl

/-- Check host integers before constructing a finite coefficient. -/
def coefficient (k : Int) : Option (Fin 16) :=
  if k < 0 then none else if h : k.toNat < 16 then some ⟨k.toNat,h⟩ else none

example : coefficient (-1) = none ∧ coefficient 19 = none ∧ coefficient 3 = some 3 := by
  decide

inductive Unsupported where
  | modulus | coefficientRange | variableProduct | saturation | effect | unrealizedOracle
  deriving DecidableEq

inductive Submission where
  | unsupported (reason : Unsupported)
  | unbound (r : Request)
  | bound (r : Request) (proof : Bound r)

inductive Evidence where
  | unknownFormat
  | finite (data : Option Table)

inductive Outcome where
  | rejected (reason : Unsupported)
  | missingBinding
  | unsupportedFormat
  | invalidInput
  | fallback (reason : Diagnosis) (result : List R × State)
  | optimized (result : List R × R)
  deriving DecidableEq

def optimizedRun {r a} (_ : Receipt r a) (ds : List Input) : Outcome :=
  .optimized (run a.tick a.start ds)

/-- Only a bound program has a baseline. Reject raw inputs before running either machine. -/
def select (a : Artifact) (s : Submission) (e : Evidence) (xs : List Nat) : Outcome :=
  match s, e with
  | .unsupported reason, _ => .rejected reason
  | .unbound _, _ => .missingBinding
  | .bound .., .unknownFormat => .unsupportedFormat
  | .bound _ h, .finite data =>
    match xs.mapM parseInput with
    | none => .invalidInput
    | some ds =>
      match data with
      | none => .fallback .missingEvidence (run baseline (0,0) ds)
      | some t =>
        if ok : diagnose a (some t) = .accepted then
          optimizedRun (finiteReceipt h (diagnose_sound ok)) ds
        else .fallback (diagnose a (some t)) (run baseline (0,0) ds)

def supported : Submission := .bound (request D) (bindSource pure_source)

example (a e xs) : select a (.unsupported .unrealizedOracle) e xs =
    .rejected .unrealizedOracle := rfl
example (a e xs) : select a (.unsupported .variableProduct) e xs =
    .rejected .variableProduct := rfl
example (a xs) : select a supported .unknownFormat xs = .unsupportedFormat := rfl
example (a e xs) : select a (.unbound (request D)) e xs = .missingBinding := rfl
example (a t) : select a supported (.finite t) [16] = .invalidInput := by rfl

example (a) : select a supported (.finite none) [3,3] =
    .fallback .missingEvidence ([9,2],(6,2)) := by
  change Outcome.fallback _ (run baseline (0,0) [3,3]) = _
  rw [show baseline = (fun s d => source s (input d)) from
    funext fun s => funext fun d => baseline_correct s d]
  rfl

theorem diagnose_complete {a t} (ok : check a t = true) :
    diagnose a (some t) = .accepted := by
  have h := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have outputs : ∀ q, t.outputs q = some (eval meaning decoder ((),q)) ∧
      t.outputs q = some (a.decode q) := fun q => ⟨(h.2 q).1, (h.2 q).2.1⟩
  have rows : ∀ q, t.rows q = some (D q) := fun q => (h.2 q).2.2.1
  simp [diagnose, ok, h.1, outputs, rows]
  exact fun q => Option.some.inj ((outputs q).1.symm.trans (outputs q).2)

example : select (compiled 3) supported (.finite (some table)) [3,3] =
    .optimized ([9,2],6) := by
  have h := twoSteps (finiteReceipt (bindSource pure_source) accepted)
  have actual : run (compiled 3).tick (compiled 3).start [3,3] = ([9,2],6) :=
    Option.some.inj h.1
  have parsed : [3,3].mapM parseInput = some [3,3] := rfl
  simp only [select, supported, parsed, dite_eq_left (diagnose_complete accepted), optimizedRun, actual]

end Examples.AffineEvidence
