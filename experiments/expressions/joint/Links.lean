import Tree
open Lean Frontier AuthorSource
namespace Joint

def Known (t : Index) (ends : List Name) (n : Name) : Prop :=
  (get t n).isSome = true ∨ n ∈ ends

def Row (t : Index) (ends : List Name) (n : Name) : Prop :=
  ∃ c es, get t n = some c ∧ edges n c = some es ∧ ∀ m ∈ es, Known t ends m

def All (p : Name → Prop) : Index → Prop
  | .leaf => True
  | .branch l k _ r => p k ∧ All p l ∧ All p r

theorem found {t : Index} {p : Name → Prop} {n : Name} {a : ConstantInfo}
    (h : All p t) (e : get t n = some a) : p n := by
  induction t with
  | leaf => contradiction
  | branch l k row r il ir =>
    simp only [All] at h
    simp only [get] at e
    split at e
    · split at e
      · subst k; exact h.1
      · contradiction
    · exact il h.2.1 e
    · exact ir h.2.2 e

theorem covers {t : Index} {l : Snapshot} {roots ends : List Name}
    (start : ∀ n ∈ roots, (get t n).isSome = true)
    (all : All (Row t ends) t) (transfer : get t = l) :
    ∀ n, Reach (get t) roots ends n → Same (get t) l n := by
  subst l
  intro n path
  have seen : (get t n).isSome = true := by
    induction path with
    | root h => exact start _ h
    | step _ a b m fresh ih =>
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ih
      obtain ⟨y,z,hy,hz,hs⟩ := found all hx
      rw [a] at hy
      cases hy
      rw [b] at hz
      cases hz
      exact (hs _ m).resolve_right fresh
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp seen
  obtain ⟨c,es,hc,he,_⟩ := found all hx
  exact ⟨c,es,hc,hc,he⟩
end Joint

namespace Joint
def Closed (t : Index) (ends es : List Name) : Prop :=
  ∀ m ∈ es, Known t ends m

theorem nil (t : Index) (ends : List Name) : Closed t ends [] := by
  intro m h
  cases h

theorem cons (t : Index) (ends : List Name) (n : Name) (ns : List Name)
    (hit : Known t ends n) (tail : Closed t ends ns) : Closed t ends (n :: ns) := by
  intro m h
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ hit
  · exact tail m h

theorem hit (t : Index) (ends : List Name) (n : Name) (a : ConstantInfo)
    (eq : get t n = some a) : Known t ends n := by
  left
  rw [eq]
  rfl

theorem link (t : Index) (ends : List Name) (n : Name) (a : ConstantInfo) (ns : List Name)
    (eq : get t n = some a) (g : edges n a = some ns)
    (children : Closed t ends ns) : Row t ends n :=
  ⟨a,ns,eq,g,children⟩

theorem finish (t : Index) (ends : List Name) (l : Index) (n : Name) (a : ConstantInfo) (r : Index)
    (h : Row t ends n) (hl : All (Row t ends) l) (hr : All (Row t ends) r) :
    All (Row t ends) (.branch l n a r) := ⟨h,hl,hr⟩
end Joint
