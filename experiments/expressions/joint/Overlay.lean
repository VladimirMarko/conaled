import Frontier

namespace Joint
open Lean Frontier AuthorSource

def fill (graph source : Snapshot) : Snapshot :=
  fun n => (graph n).or (source n)

theorem extend {g s : Snapshot} {n : Name} {c : ConstantInfo} (eq : g n = some c) :
    fill g s n = some c := by simp [fill, eq]

theorem agree {g g' : Snapshot} {roots ends : List Name}
    (ok : ∀ n, Reach g roots ends n → Same g g' n) (s s' : Snapshot) :
    ∀ n, Reach (fill g s) roots ends n → Same (fill g s) (fill g' s') n := by
  have keep : ∀ n, Reach g roots ends n → Same g (fill g s) n := by
    intro n r
    obtain ⟨c,es,h,_,e⟩ := ok n r
    exact ⟨c,es,h,extend h,e⟩
  intro n r
  obtain ⟨c,es,h,j,e⟩ := ok n (transfer keep n r)
  exact ⟨c,es,extend h,extend j,e⟩

theorem exact_overlap (g s : Snapshot) (n : Name) :
    s n = fill g s n ↔ ∀ c, g n = some c → s n = some c := by
  cases eq : g n <;> simp [fill,eq]
end Joint
