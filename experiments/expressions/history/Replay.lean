import Edit

namespace AuthorSource.History
open Lean Auxiliary

structure Revision where
  bytes : ByteArray
  full : List Entry
  env : Snapshot

def Place.key (p : Place) := Name.str `AuthorText ("user_" ++ p.name)

/-- Stop at a written node or the entire argument replacing one omission.
Every path inside the group traverses only applications. -/
def fits (p : Place) (r : Route) : Bool :=
  decide (Side.body ∉ r) && (localTerm r [] p.group).isSome

def accepts (base : Snapshot) (p : Place) (v : Revision) (g : Group) :=
  !g.isEmpty && decide p.names.Nodup && g.all fun d =>
    fits p d.1 && verify v.bytes base v.env p.entries v.full p.key (p.prefix ++ d.1) p.names d.2

structure Valid (base : Snapshot) (p : Place) (v : Revision) (g : Group) : Prop where
  parsed : readFile v.bytes = some p.entries
  expanded : Expansion p.entries v.full
  installed : Corresponds base v.env [] v.full
  unique : p.names.Nodup
  matched : ∀ d ∈ g, fits p d.1 = true ∧ Seen v.env v.full p.key (p.prefix ++ d.1) d.2

theorem accepted {base p v g} (ok : accepts base p v g = true) : Valid base p v g := by
  simp only [accepts,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨ne,nd⟩,h⟩ := ok
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil g (by rintro rfl; contradiction)
  obtain ⟨a,b,c,_⟩ := seen (h d hd).2
  exact ⟨a,b,c,nd,fun k hk => ⟨(h k hk).1,(seen (h k hk).2).2.2.2⟩⟩

def check (base : Snapshot) (p : Place) (v w : Revision) (g : Group) (es : List Edit) :=
  accepts base p v g && (replay g es p).any fun q => accepts base q w g

theorem sound {base p v w g es} (ok : check base p v w g es = true) :
    Valid base p v g ∧ ∃ q, replay g es p = some q ∧ Keeps g p q ∧ Valid base q w g := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases h : replay g es p with
  | none => simp [h] at b
  | some q =>
    rw [h] at b
    exact ⟨accepted a,q,rfl,retained h,accepted b⟩

end AuthorSource.History
