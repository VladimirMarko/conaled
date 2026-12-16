import Links

open Lean AuthorSource Frontier
namespace Repair

abbrev Region := Name → Prop

def Cell (s t : Snapshot) (ends : List Name) (zone : Region) (n : Name) : Prop :=
  ∃ a es, s n = some a ∧ t n = some a ∧ edges n a = some es ∧
    ∀ m ∈ es, m ∉ ends → zone m

structure Certificate (s t : Snapshot) (roots ends : List Name) (zone : Region) : Prop where
  starts : ∀ n ∈ roots, zone n
  rows : ∀ n, zone n → Cell s t ends zone n

variable {s t u v : Snapshot} {roots ends : List Name} {A B : Region}

theorem Certificate.sound (ok : Certificate s t roots ends A) (n : Name)
    (h : Reach s roots ends n) : Same s t n := by
  have inside : A n := by
    induction h with
    | root h => exact ok.starts _ h
    | step _ eq ed mem fresh ih =>
      obtain ⟨a,es,old,_,out,next⟩ := ok.rows _ ih
      rw [eq] at old
      cases old
      rw [ed] at out
      cases out
      exact next _ mem fresh
  obtain ⟨a,es,x,y,z,_⟩ := ok.rows n inside
  exact ⟨a,es,x,y,z⟩

theorem Certificate.repair (ok : Certificate s t roots ends A) (dirty : Region)
    (keep : ∀ n, B n → ¬dirty n → A n ∧ u n = s n ∧ v n = t n)
    (cut : ∀ n a es, B n → ¬dirty n → s n = some a → edges n a = some es →
      ∀ m ∈ es, A m → B m)
    (validate : ∀ n, B n → dirty n → Cell u v ends B n)
    (start : ∀ n ∈ roots, B n) : Certificate u v roots ends B := by
  refine ⟨start, ?_⟩
  intro n hb
  by_cases d : dirty n
  · exact validate n hb d
  obtain ⟨ha,l,r⟩ := keep n hb d
  obtain ⟨a,es,x,y,z,next⟩ := ok.rows n ha
  exact ⟨a,es,l.trans x,r.trans y,z,fun m i e => cut n a es hb d x z m i (next m i e)⟩

end Repair
