import Path

/-! A selected first-order projection. Constants retain their ordered levels.
References are to the named binding occurrences of an approved context. -/
namespace AuthorSource.History
open Lean Auxiliary

inductive Mark where
  | slot (x : String)
  | fixed (n : Name) (us : List Level)
  | app (f a : Mark)

def Mark.render (xs : List String) : Mark → Option (E × List (Nat × String))
  | .slot x => do
    let i ← xs.idxOf? x
    return (.bvar i, [(i,x)])
  | .fixed n us => some (.const n us, [])
  | .app f a => do
    let (h,l) ← f.render xs
    let (b,r) ← a.render xs
    return (.app h b, l ++ r)

inductive Names (xs : List String) : Mark → E → Prop where
  | slot (h : xs[i]? = some x) : Names xs (.slot x) (.bvar i)
  | fixed : Names xs (.fixed n us) (.const n us)
  | app : Names xs f h → Names xs a b → Names xs (.app f a) (.app h b)

/-- The expanded context may differ from the one used to predict the indices.
Checking every selected owner in that context suffices. -/
theorem rendered {xs ys : List String} {m : Mark} {e os}
    (h : m.render xs = some (e,os)) (ok : ∀ p ∈ os, ys[p.1]? = some p.2) :
    Names ys m e := by
  induction m generalizing e os with
  | slot x =>
    simp [Mark.render, Option.bind_eq_some_iff] at h
    obtain ⟨i,_,rfl,rfl⟩ := h
    exact .slot (ok (i,x) (.head _))
  | fixed n us =>
    simp [Mark.render] at h
    exact h.1 ▸ Names.fixed
  | app f a hf ha =>
    simp [Mark.render, Option.bind_eq_some_iff] at h
    obtain ⟨u,l,hu,v,r,hv,rfl,rfl⟩ := h
    exact .app (hf hu fun p hp => ok p (List.mem_append_left _ hp))
      (ha hv fun p hp => ok p (List.mem_append_right _ hp))

def Seen (env : Snapshot) (full : List Entry) (n : Name) (path : List Side) (m : Mark) :=
  ∃ x ty t xs u e, Entry.declare x true ty (some t) ∈ full ∧
    (Entry.declare x true ty (some t)).key.2 = n ∧
    localTerm path [] t = some (xs,u) ∧ Names xs m e ∧
    (select env n).bind (focus path) = some e

def verify (approved : ByteArray) (base env : Snapshot)
    (draft full : List Entry) (n : Name) (path : List Side) (xs : List String) (m : Mark) :=
  match m.render xs with
  | none => false
  | some (e,os) => checkSelection approved base env draft full n [⟨path,e,os⟩]

theorem seen {approved base env draft full n path xs m}
    (ok : verify approved base env draft full n path xs m = true) :
    readFile approved = some draft ∧ Expansion draft full ∧ Corresponds base env [] full ∧
    Seen env full n path m := by
  unfold verify at ok
  split at ok
  · contradiction
  next e os he =>
    obtain ⟨a,b,c,h⟩ := selection_sound ok
    obtain ⟨⟨x,ty,t,ys,u,mem,key,loc,names⟩,focusEq⟩ := h _ (.head _)
    exact ⟨a,b,c,x,ty,t,ys,u,e,mem,key,loc,rendered he names,focusEq⟩

end AuthorSource.History
