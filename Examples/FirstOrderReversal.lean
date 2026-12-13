import SquareKit.FirstOrderReversal
import Examples.FlagPacket
import SquareKit.ListFoldCompiler

namespace SquareKit.FirstOrderReversal.Examples
open FirstOrderCompiler

theorem flag_spec_iff (other : {a b : Ty} → FlagPacket.Prim a b → Val Nat a → Val Nat b) :
    Correct (StackMachine.target FlagPacket.Prim FlagPacket.interpret)
      (fun f => f.spec) other ↔
    ∀ {a b : Ty} (p : FlagPacket.Prim a b) x, FlagPacket.interpret p x = other p x :=
  correct_iff_primitive (StackMachine.sound FlagPacket.Prim FlagPacket.interpret) other

/-- Transfer the test from the certified specification to running code.
Only the empty tail is needed for necessity. -/
theorem flag_stack_iff (other : {a b : Ty} → FlagPacket.Prim a b → Val Nat a → Val Nat b) :
    (∀ {Γ a} (t : Term FlagPacket.Prim Γ a) (ρ : Val Nat (context Γ)) (s : List Ty)
      (z : StackMachine.Stack Nat s),
      StackMachine.run FlagPacket.interpret
        ((compile (StackMachine.target FlagPacket.Prim FlagPacket.interpret) t).code s)
        (ρ, z) = (eval other t ρ, z)) ↔
    ∀ {a b : Ty} (p : FlagPacket.Prim a b) x, FlagPacket.interpret p x = other p x := by
  rw [← flag_spec_iff]
  constructor
  · intro runs Γ a t ρ
    have h := runs t ρ [] ()
    rw [(compile (StackMachine.target FlagPacket.Prim FlagPacket.interpret) t).correct] at h
    exact congrArg Prod.fst h
  · intro h Γ a t ρ s z
    rw [(compile (StackMachine.target FlagPacket.Prim FlagPacket.interpret) t).correct]
    exact congrArg (fun y => (y, z)) (h t ρ)

/-- Swapping the two interpretations of a bit is visible at one primitive.
The reference stack target remains fixed throughout the comparison. -/
def reversed : {a b : Ty} → FlagPacket.Prim a b → Val Nat a → Val Nat b
  | _, _, .mux, (f, low, high) => if f = 0 then high else low
  | _, _, .old p, x => LanguagePacket.denote p x
  | _, _, .zero, _ => 0

example : ¬ Correct (StackMachine.target FlagPacket.Prim FlagPacket.interpret)
    (fun f => f.spec) reversed := by
  intro h
  have hp := (correct_iff_primitive
    (StackMachine.sound FlagPacket.Prim FlagPacket.interpret) reversed).mp h .mux (0, 0, 1)
  exact Nat.zero_ne_one hp

/-- What remains of Sound when testing primitive correctness without
the composition law. Each equation still ranges over arbitrary arrows. -/
def Remaining {P : Ty → Ty → Type} (K : Target P)
    (D : {a b : Ty} → K.Hom a b → Val Nat a → Val Nat b) : Prop :=
  (∀ {a} (x : Val Nat a), D K.ident x = x) ∧
  (∀ {a} (x : Val Nat a), D K.terminal x = ()) ∧
  (∀ {a b} (x : Val Nat (.prod a b)), D K.fst x = x.1) ∧
  (∀ {a b} (x : Val Nat (.prod a b)), D K.snd x = x.2) ∧
  (∀ {a b c} (f : K.Hom a b) (g : K.Hom a c) x,
    D (K.pair f g) x = (D f x, D g x))

namespace Tagged

inductive Op : Ty → Ty → Type
  | succ : Op .base .base

def meaning : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .succ, x => x+1

structure Arrow (a b : Ty) where
  fn : Val Nat a → Val Nat b
  marked : Bool

def hide : (b : Ty) → Val Nat b → Val Nat b
  | .base, _ => 0
  | .unit, x => x
  | .prod _ _, x => x

def observe {a b : Ty} (f : Arrow a b) (x : Val Nat a) : Val Nat b :=
  if f.marked then hide b (f.fn x) else f.fn x

/-- Pairing uses the two observations, including on marked arrows.
Composition uses stored functions. Only the primitive bears a mark. -/
def target : Target Op where
  Hom := Arrow
  ident := ⟨id, false⟩
  comp g f := ⟨g.fn ∘ f.fn, false⟩
  terminal := ⟨fun _ => (), false⟩
  fst := ⟨Prod.fst, false⟩
  snd := ⟨Prod.snd, false⟩
  pair f g := ⟨fun x => (observe f x, observe g x), false⟩
  primitive p := ⟨meaning p, true⟩

theorem retained : Remaining target observe :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

example : observe (target.pair (target.primitive .succ) (target.primitive .succ)) 0 = (0,0) := rfl

theorem bad_primitive : observe (target.primitive .succ) 0 ≠ meaning Op.succ 0 :=
  Nat.zero_ne_one

theorem bad_composition :
    observe (target.comp (target.primitive .succ) target.ident) 0 ≠
      observe (target.primitive .succ) (observe target.ident 0) :=
  Ne.symm Nat.zero_ne_one


def variableCode (v : Var Γ a) : Arrow (context Γ) a := compileVar target v

def code (t : Term Op Γ a) : Arrow (context Γ) a := compile target t

theorem clear (t : Term Op Γ a) : (code t).marked = false := by
  cases t with
  | var v => cases v <;> rfl
  | _ => rfl

theorem observe_code (t : Term Op Γ a) (ρ : Val Nat (context Γ)) :
    observe (code t) ρ = (code t).fn ρ := by
  simp [observe, clear]

theorem variable_correct (v : Var Γ a) (ρ : Val Nat (context Γ)) :
    (variableCode v).fn ρ = lookup v ρ := by
  induction v with
  | here => rfl
  | there _ ih => exact ih ρ.1

theorem stored_correct (t : Term Op Γ a) (ρ : Val Nat (context Γ)) :
    (code t).fn ρ = eval meaning t ρ := by
  induction t with
  | var v => exact variable_correct v ρ
  | unit => rfl
  | pair u v hu hv =>
    change (observe (code u) ρ, observe (code v) ρ) = _
    rw [observe_code, observe_code, hu, hv]
    rfl
  | fst _ ih => exact congrArg Prod.fst (ih ρ)
  | snd _ ih => exact congrArg Prod.snd (ih ρ)
  | prim p _ ih => exact congrArg (meaning p) (ih ρ)
  | letE u v hu hv =>
    change (code v).fn (ρ, observe (code u) ρ) = _
    rw [observe_code, hu]
    exact hv _

theorem all_terms : Correct target observe meaning := by
  intro Γ a t ρ
  exact (observe_code t ρ).trans (stored_correct t ρ)

theorem bad_probe : ¬ ProbeCommutes target observe := by
  intro h
  exact bad_primitive (all_terms.primitive_iff_probe.mpr h .succ 0)

end Tagged

namespace Functions
open Tagged (Op meaning)

abbrev target := ListFoldCompiler.functionScalar meaning

def diagonal (n : Nat) : (b : Ty) → Val Nat b
  | .base => n
  | .unit => ()
  | .prod a b => (diagonal n a, diagonal n b)

/-- Change only the observation of maps *from* a bare scalar.
A context is always represented by unit or a product. -/
def observe : {a b : Ty} → target.Hom a b → Val Nat a → Val Nat b
  | .base, b, _, n => diagonal n b
  | .unit, _, f, x => f x
  | .prod _ _, _, f, x => f x

theorem retained : Remaining target observe := by
  refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro a x
    cases a <;> rfl
  · intro a x
    cases a <;> rfl
  · intro a b c f g x
    cases a <;> rfl

theorem all_terms : Correct target observe meaning := by
  intro Γ a t ρ
  have h := compile_sound target (ListFoldCompiler.functionScalarSound meaning) t ρ
  cases Γ <;> exact h

theorem bad_primitive : observe (target.primitive .succ) 0 ≠ meaning Op.succ 0 :=
  Nat.zero_ne_one

theorem bad_probe : ¬ ProbeCommutes target observe := by
  intro h
  exact bad_primitive (all_terms.primitive_iff_probe.mpr h .succ 0)

end Functions
end SquareKit.FirstOrderReversal.Examples
