import Mathlib.Data.Set.Image
import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option warningAsError true
namespace Promises

variable {I O : Type}

def Covered (d : I → Prop) (r : I → O → Prop) : Prop :=
  ∀ i, d i → ∃ o, r i o

def Ensures (d : I → Prop) (r test : I → O → Prop) : Prop :=
  ∀ i, d i → ∀ o, r i o → test i o

def Implements (d : I → Prop) (r : I → O → Prop) (f : I → O) : Prop :=
  ∀ i, d i → r i (f i)

theorem implements {d : I → Prop} {r test : I → O → Prop} {f : I → O}
    (h : Implements d r f) (k : Ensures d r test) :
    Covered d r ∧ Implements d test f :=
  ⟨fun i hi => ⟨_, h i hi⟩, fun i hi => k i hi _ (h i hi)⟩

/-- Forget an observation by taking the direct image of both relations. -/
theorem forget {V : Type} (view : O → V) {d : I → Prop} {r test : I → O → Prop}
    (h : Ensures d r test) :
    Ensures d (fun i => Set.image view {o | r i o})
      (fun i => Set.image view {o | test i o}) := by
  rintro i hi _ ⟨o,ho,rfl⟩
  exact ⟨o,h i hi o ho,rfl⟩

end Promises
