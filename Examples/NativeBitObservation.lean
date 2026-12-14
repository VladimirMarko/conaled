import Examples.NativeBitFeed

namespace SquareKit.NativeBit.Semantics.Feeds
open FlagPacket Function

abbrev Data := Nat × Bool

def payload (p : Policy) (r : Data) := pick (answer r.2 p) (r.1 + 1)
def fields (p : Policy) (r : Data) := (r.1 + 1, payload p r)

def walk (b : Bool) : Policy → List Bool
  | .keep | .zero => []
  | .ifSet y n => b :: if b then walk b y else walk b n

def route (p : Policy) (r : Data) := walk r.2 p

def sensitive (p : Policy) := decide (answer false p ≠ answer true p)

def usesBit : Policy → Bool
  | .keep | .zero => false
  | .ifSet _ _ => true

theorem result_iff (p : Policy) (r t : Data) :
    payload p r = payload p t ↔
      (sensitive p = true → r.2 = t.2) ∧ (answer r.2 p = true → r.1 = t.1) := by
  rcases r with ⟨x, a⟩
  rcases t with ⟨y, b⟩
  cases a <;> cases b <;> cases h : answer false p <;> cases k : answer true p <;>
    simp [payload, pick, value, sensitive, h, k]

theorem fields_iff (p : Policy) (r t : Data) :
    fields p r = fields p t ↔ r.1 = t.1 ∧ (sensitive p = true → r.2 = t.2) := by
  simp only [fields, Prod.mk.injEq, Nat.add_right_cancel_iff, result_iff]
  tauto

theorem control_iff (p : Policy) (r t : Data) :
    route p r = route p t ↔ (usesBit p = true → r.2 = t.2) := by
  cases p with
  | zero | keep => simp [route, walk, usesBit]
  | ifSet y n =>
    simp only [route, walk, usesBit, List.cons.injEq, true_implies]
    exact ⟨And.left, fun e => ⟨e, by rw [e]⟩⟩

variable {A : Type*} {B : Type*} (args : A → Data) (obs : A → B)

theorem for_results :
    (∀ p, FactorsThrough (payload p ∘ args) obs) ↔ FactorsThrough args obs := by
  constructor
  · intro h a b e
    have k := (result_iff .keep (args a) (args b)).mp (h .keep e)
    have f := (result_iff gate (args a) (args b)).mp (h gate e)
    exact Prod.ext (k.2 rfl) (f.1 rfl)
  · exact fun h p _ _ e => congrArg (payload p) (h e)

theorem for_packets :
    (∀ p, FactorsThrough (fields p ∘ args) obs) ↔ FactorsThrough args obs := by
  constructor
  · intro h a b e
    have f := (fields_iff gate (args a) (args b)).mp (h gate e)
    exact Prod.ext f.1 (f.2 rfl)
  · exact fun h p _ _ e => congrArg (fields p) (h e)

theorem for_routes :
    (∀ p, FactorsThrough (route p ∘ args) obs) ↔ FactorsThrough (Prod.snd ∘ args) obs := by
  constructor
  · intro h a b e
    exact (control_iff gate (args a) (args b)).mp (h gate e) rfl
  · exact fun h p a b e => (control_iff p (args a) (args b)).mpr (fun _ => h e)

theorem decoder {C : Type*} (g : A → C) :
    (∃ decode : Set.range obs → C, ∀ a, decode ⟨obs a, a, rfl⟩ = g a) ↔
      FactorsThrough g obs := by
  constructor
  · rintro ⟨d, hd⟩ a b e
    rw [← hd a, ← hd b]
    exact congrArg d (Subtype.ext e)
  · intro h
    exact ⟨fun b => g b.property.choose, fun a => h (Exists.choose_spec
      (show ∃ x, obs x = obs a from ⟨a, rfl⟩))⟩

end SquareKit.NativeBit.Semantics.Feeds
