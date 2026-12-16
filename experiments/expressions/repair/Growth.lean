import Repair

open Lean AuthorSource Frontier Joint
namespace Repair

def present (t : Index) : Region := fun n => (get t n).isSome = true

theorem initial {t : Index} {live : Snapshot} {roots ends : List Name}
    (start : ∀ n ∈ roots, present t n)
    (all : All (Row t ends) t) (matchLive : get t = live) :
    Certificate (get t) live roots ends (present t) := by
  subst live
  refine ⟨start, ?_⟩
  intro n h
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨b,es,l,e,out⟩ := found all eq
  exact ⟨b,es,l,l,e,fun m i f => (out m i).resolve_right f⟩

def setRow (s : Snapshot) (k : Name) (a : ConstantInfo) : Snapshot :=
  fun n => if n = k then some a else s n

def extend (A : Region) (k : Name) : Region := fun n => n = k ∨ A n

variable {s t : Snapshot} {roots ends : List Name} {A : Region}

theorem Certificate.write (ok : Certificate s t roots ends A)
    {k : Name} {a : ConstantInfo} {es : List Name} (ed : edges k a = some es)
    (out : ∀ m ∈ es, m ∉ ends → extend A k m) :
    Certificate (setRow s k a) (setRow t k a) roots ends (extend A k) := by
  apply ok.repair (fun n => n = k)
  · intro n h d
    exact ⟨Or.resolve_left h d, ite_eq_right d, ite_eq_right d⟩
  · exact fun _ _ _ _ _ _ _ _ _ h => .inr h
  · rintro _ _ rfl
    exact ⟨a,es,ite_eq_left rfl,ite_eq_left rfl,ed,out⟩
  · exact fun n i => .inr (ok.starts n i)

end Repair
