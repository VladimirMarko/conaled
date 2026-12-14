import Examples.NativeBitObservation

namespace SquareKit.NativeBit.Semantics.Feeds
open FlagPacket

def args (n : Nat) (s : Switch) (x : Nat) (a b : Bool) : Data := (x+n, s.select a b)

def Agrees {Y : Type} (view : Policy → Data → Y) (p : Policy) (n : Nat) (s : Switch) :=
  ∀ x a b, view p (x, a) = view p (args n s x a b)

def usesKey (p : Policy) := answer false p || answer true p

def keepFlag (s : Switch) (need : Bool) := !need || decide (s = .original)
def keepKey (n : Nat) (need : Bool) := !need || decide (n = 0)

theorem same_switch (s : Switch) (b : Bool) :
    keepFlag s b = true ↔ ∀ u v, b = true → u = s.select u v := by
  cases s with
  | original => simp [keepFlag, Switch.select]
  | fresh => cases b <;> decide
  | lit x => cases x <;> cases b <;> decide

def resultOK (p : Policy) (n : Nat) (s : Switch) :=
  keepFlag s (sensitive p) && keepKey n (usesKey p)

def packetOK (p : Policy) (n : Nat) (s : Switch) :=
  keepFlag s (sensitive p) && decide (n = 0)

def routeOK (p : Policy) (_ : Nat) (s : Switch) := keepFlag s (usesBit p)

theorem results (p : Policy) (n : Nat) (s : Switch) :
    resultOK p n s = true ↔ Agrees payload p n s := by
  simp only [resultOK, Bool.and_eq_true, same_switch, Agrees, result_iff, args]
  constructor
  · rintro ⟨hs, hk⟩ x u v
    refine ⟨hs u v, fun e => ?_⟩
    have h : usesKey p = true := by cases u <;> simp [usesKey, e]
    simp [keepKey, h] at hk
    rw [hk, Nat.add_zero]
  · intro h
    refine ⟨fun u v => (h 0 u v).1, ?_⟩
    have k (u : Bool) (e : answer u p = true) : n = 0 := by
      have l := (h 0 u false).2 e
      omega
    cases a : answer false p <;> cases b : answer true p <;>
      simp [keepKey, usesKey, a, b] <;> first | exact k false a | exact k true b

theorem packets (p : Policy) (n : Nat) (s : Switch) :
    packetOK p n s = true ↔ Agrees fields p n s := by
  simp only [packetOK, Bool.and_eq_true, same_switch, decide_eq_true_eq, Agrees, fields_iff, args]
  exact ⟨fun ⟨h, e⟩ x u v => ⟨by omega, h u v⟩,
    fun h => ⟨fun u v => (h 0 u v).2, by have := (h 0 false false).1; omega⟩⟩

theorem controls (p : Policy) (n : Nat) (s : Switch) :
    routeOK p n s = true ↔ Agrees route p n s := by
  simp only [routeOK, same_switch, Agrees, control_iff, args]
  exact ⟨fun h _ => h, fun h => h 0⟩

end SquareKit.NativeBit.Semantics.Feeds
