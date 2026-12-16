import Bindings
import Derived
import Base
import Examples.CharacterSource
open AuthorSource NamedRows ScopedFamily

noncomputable def requested := String.ofList Live.letters

theorem parsed : readFile requested.toUTF8 = some Live.entries := by
  unfold requested
  rw [read_utf8, String.toList_ofList]
  decide +kernel

noncomputable def base : Snapshot := fun n => Base.items.lookup n

theorem corresponding : Corresponds base combined [] Live.entries :=
  firstError_sound (by decide +kernel)
