import Base
import Live

open AuthorSource

noncomputable def base : Snapshot := fun n => Base.items.lookup n
noncomputable def live : Snapshot := fun n => Live.items.lookup n

theorem accepted : firstError base live [] Live.entries = none := by decide +kernel
