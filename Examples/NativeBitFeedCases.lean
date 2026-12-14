import Examples.NativeBitExecution
namespace SquareKit.NativeBit.Semantics.Feeds
open DependentTheoryMaps DependentPairPresentations FlagPacket

#guard recognize (Plan.mk 2 .fresh gate).emitted == some ⟨2, .fresh, gate⟩
#guard recognize (Plan.mk 0 (.lit true) .zero).emitted == some ⟨0, .original, .zero⟩
#guard recognize (Plan.mk 1 (.lit false) nested).emitted == some ⟨1, .lit false, nested⟩
#guard !resultOK gate 0 .fresh && !packetOK gate 1 .original
#guard resultOK .zero 2 .fresh && !packetOK .zero 2 .fresh
#guard packetOK (.ifSet .keep .keep) 0 .fresh && !routeOK (.ifSet .keep .keep) 0 .fresh

theorem erased_flag (x : Nat) (a b : Bool) :
    let l := Plan.mk 0 (.lit false) gate
    let r := Plan.mk 0 (.lit true) gate
    readBody l.emitted = readBody r.emitted ∧
    (Split.extended packet pick).eval (assignment x a b) l.emitted ≠
      (Split.extended packet pick).eval (assignment x a b) r.emitted := by
  dsimp only
  rw [Plan.observed, Plan.observed, Plan.denotes, Plan.denotes]
  exact ⟨rfl, by change val (.number 0) ≠ val (.number (x+1)); intro h; cases h⟩

theorem erased_key (x : Nat) (a b : Bool) :
    let l := Plan.mk 0 .original .keep
    let r := Plan.mk 1 .original .keep
    readBody l.emitted = readBody r.emitted ∧
    payload l.policy (l.supplied x a b) ≠ payload r.policy (r.supplied x a b) := by
  dsimp only
  rw [Plan.observed, Plan.observed]
  exact ⟨rfl, Nat.ne_of_lt (Nat.lt_succ_self (x+1))⟩

theorem live_test (x : Nat) :
    let p := Policy.ifSet .keep .keep
    fields p (x, true) = fields p (x, false) ∧ route p (x, true) ≠ route p (x, false) :=
  ⟨rfl, by intro h; cases h⟩

theorem unreachable (x : Nat) (b : Bool) (u : Policy) :
    let p := Policy.ifSet (.ifSet .keep u) .zero
    fields p (x, b) = fields gate (x, b) ∧ route p (x, b) = route nested (x, b) ∧
      (route p (x, b) = route gate (x, b) ↔ b = false) := by
  cases b <;> exact ⟨rfl, rfl, by simp [route, walk, gate]⟩

/-- Deliberately malformed. A number occupies the bit position. -/
def outside := translate.act (body (shift 0) (key (shift 0)) gate)
#guard readBody outside == some gate && (recognize outside).isNone

open Function

theorem bit_only :
    (∀ p, FactorsThrough (route p ∘ (id : Data → Data)) Prod.snd) ∧
    ¬(∀ p, FactorsThrough (payload p ∘ (id : Data → Data)) Prod.snd) ∧
    ¬(∀ p, FactorsThrough (fields p ∘ (id : Data → Data)) Prod.snd) := by
  rw [for_routes, for_results, for_packets]
  have no : ¬FactorsThrough (id : Data → Data) Prod.snd :=
    fun h => Nat.zero_ne_one (congrArg Prod.fst (h (a := (0, true)) (b := (1, true)) rfl))
  exact ⟨fun _ _ h => h, no, no⟩

example (x : Nat) (a b : Bool) :
    ∃ decode : Set.range Plan.emitted → Nat × Nat, ∀ r : Plan,
      decode ⟨r.emitted, r, rfl⟩ = fields r.policy (r.supplied x a b) :=
  (decoder Plan.emitted (fun r => fields r.policy (r.supplied x a b))).mpr
    (fun _ _ e => (observations e x a b).1)

open FirstOrderCompiler StackMachine
variable {tail : List Ty}

example (z : Stack Nat tail) (x : Nat) :
    ∃ t, recognize (Plan.mk 2 .fresh gate).emitted = some t ∧
      ((t.machine tail).execute interpret flagTest (runtime x false true, z)).1 =
        ((x + 3, x + 3), z) := by
  obtain ⟨t, h⟩ := complete (Plan.mk 2 .fresh gate)
  exact ⟨t, h, (run_recognized _ h x false true z).1⟩

def equalArms := Plan.mk 0 .fresh (.ifSet .keep .keep)

example (z : Stack Nat tail) :
    (∀ x a b, (old equalArms.policy x a z).1 =
      ((equalArms.machine tail).execute interpret flagTest (runtime x a b, z)).1) ∧
    ¬(∀ x a b, (old equalArms.policy x a z).2.route =
      ((equalArms.machine tail).execute interpret flagTest (runtime x a b, z)).2.route) :=
  ⟨(old_packet equalArms z).mp rfl, fun h => Bool.noConfusion
    (show false = true from (old_route equalArms z).mpr h)⟩

example (z : Stack Nat tail) :
    let r := Plan.mk 2 .fresh .zero
    ∀ x a b, (old r.policy x a z).1.1.2 =
      ((r.machine tail).execute interpret flagTest (runtime x a b, z)).1.1.2 :=
  (old_result _ z).mp rfl

end SquareKit.NativeBit.Semantics.Feeds
