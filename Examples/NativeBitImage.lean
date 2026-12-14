import Examples.NativeBitRecognition

namespace SquareKit.NativeBit.Semantics.Feeds
open DependentTheoryMaps DependentPairPresentations FlagPacket

/-- A syntactic discriminator. It only follows the split, pair and root flag.
It need not respect the typing rules or equations. -/
def probe : DependentPairJudgments.Contextual.Algebra (Sig eliminationSignature) Bool where
  op
    | .inl .split, e => e (4 : Fin 5) (fun _ => false)
    | .inl .pack, e => e (3 : Fin 4) (fun _ => false)
    | .inr ⟨5, _⟩, e => e (1 : Fin 4) (fun _ => false)
    | .inr ⟨2, _⟩, _ => true
    | _, _ => false
  IsType _ := True
  Has _ _ := True

def switches (a b : Bool) : Extra → Bool :=
  Sum.elim (fun _ => b) (Sum.elim (fun _ => a) (fun _ => false))

theorem detects (a b : Bool) (n : Nat) (s : Switch) (y z : Policy) :
    probe.eval (switches a b) (Plan.mk n s (.ifSet y z)).emitted = s.select a b := by
  unfold Plan.emitted Plan.sourceBody program
  rw [subst_body, exact_body, emittedBody, quote_emit]
  cases s with
  | original | fresh => rfl
  | lit v => cases v <;> rfl

theorem Switch.ext {s t : Switch} (h : ∀ a b, s.select a b = t.select a b) : s = t := by
  have inv (u : Switch) :
      (match u.select true false, u.select false true with
        | true, false => Switch.original
        | false, true => Switch.fresh
        | v, _ => Switch.lit v) = u := by
    cases u with
    | lit v => cases v <;> rfl
    | _ => rfl
  exact (inv s).symm.trans (by rw [h, h]; exact inv t)

theorem same_program (n : Nat) (p : Policy) (s t : Switch) :
    (Plan.mk n s p).emitted = (Plan.mk n t p).emitted ↔ (usesBit p = true → s = t) := by
  cases p with
  | keep | zero =>
    refine ⟨fun _ h => by contradiction, fun _ => ?_⟩
    all_goals
      unfold Plan.emitted Plan.sourceBody program
      rw [subst_body, subst_body]
      rfl
  | ifSet y z =>
    constructor
    · intro h _
      apply Switch.ext
      intro a b
      rw [← detects a b n s y z, ← detects a b n t y z, h]
    · intro h
      rw [h rfl]

theorem exact_image (r t : Plan) : r.emitted = t.emitted ↔
    r.steps = t.steps ∧ r.policy = t.policy ∧ (usesBit r.policy = true → r.switch = t.switch) := by
  have k (e : r.emitted = t.emitted) : r.steps = t.steps := by
    rw [← r.offset_emitted, ← t.offset_emitted, e]
  have p (e : r.emitted = t.emitted) : r.policy = t.policy :=
    Option.some.inj (r.observed.symm.trans ((congrArg readBody e).trans t.observed))
  rcases r with ⟨n, s, y⟩
  rcases t with ⟨m, t, z⟩
  change _ ↔ n = m ∧ y = z ∧ _
  constructor
  · intro h
    refine ⟨k h, p h, ?_⟩
    obtain rfl : n = m := k h
    obtain rfl : y = z := p h
    exact (same_program _ _ _ _).mp h
  · rintro ⟨rfl, rfl, h⟩
    exact (same_program _ _ _ _).mpr h

theorem observations {r t : Plan} (e : r.emitted = t.emitted) (x : Nat) (a b : Bool) :
    fields r.policy (r.supplied x a b) = fields t.policy (t.supplied x a b) ∧
    route r.policy (r.supplied x a b) = route t.policy (t.supplied x a b) := by
  obtain ⟨k, p, s⟩ := (exact_image r t).mp e
  rw [Plan.supplied, Plan.supplied, k, p, fields_iff, control_iff]
  rw [p] at s
  refine ⟨⟨rfl, fun h => ?_⟩, fun h => ?_⟩
  · have u : usesBit t.policy = true := by
      revert h
      cases t.policy <;> first | decide | exact fun _ => rfl
    rw [s u]
  · rw [s h]

open FirstOrderCompiler StackMachine in
theorem run_recognized (r : Plan) {t : Plan} (h : recognize r.emitted = some t)
    (x : Nat) (a b : Bool) {tail : List Ty} (z : Stack Nat tail) :
    let y := (t.machine tail).execute interpret flagTest (runtime x a b, z)
    y.1 = (fields r.policy (r.supplied x a b), z) ∧
    y.2.route = route r.policy (r.supplied x a b) ∧
    (Split.extended packet pick).eval (assignment x a b) r.emitted = val (.number y.1.1.2) := by
  obtain ⟨f, g⟩ := observations (sound h) x a b
  rw [f, g, sound h]
  exact t.executed x a b z

end SquareKit.NativeBit.Semantics.Feeds
