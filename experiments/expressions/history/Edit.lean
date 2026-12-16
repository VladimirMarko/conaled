import Place

namespace AuthorSource.History
open Auxiliary

abbrev Route := List Side
abbrev Group := List (Route × Mark)

def apart : Route → Route → Bool
  | .fn :: a, .fn :: b | .arg :: a, .arg :: b => apart a b
  | .arg :: _, .fn :: _ | .fn :: _, .arg :: _ => true
  | _, _ => false

def replaceAt (b : Term) : Route → Term → Option Term
  | [], _ => some b
  | .fn :: r, .app f a => return .app (← replaceAt b r f) a
  | .arg :: r, .app f a => return .app f (← replaceAt b r a)
  | _, _ => none

theorem untouched {b r s t u} (ok : replaceAt b r t = some u) (h : apart r s = true)
    (xs : List String) : localTerm s xs u = localTerm s xs t := by
  induction r generalizing t u s with
  | nil => cases s <;> simp [apart] at h
  | cons i r ih =>
    cases s with
    | nil => cases i <;> simp [apart] at h
    | cons j s =>
      cases i <;> cases j <;> cases t <;> simp [apart,replaceAt,Option.bind_eq_some_iff] at h ok
      all_goals obtain ⟨v,hv,rfl⟩ := ok
      all_goals first | rfl | (simp only [localTerm]; exact ih hv h)

inductive Edit where
  | wrap (outer : Shell)
  | duplicate (outer left right : Shell) (chooseRight : Option Bool)
  | change (atPath : Route) (fresh : Term)
  | extend (params : Params)
  | erase

def Edit.apply (g : Group) (p : Place) : Edit → Option Place
  | .wrap out => some {p with around := p.around ++ out}
  | .duplicate out l r choice => do
    let right ← choice
    let inner := if right then Frame.right (plug l p.group) :: r
      else Frame.left (plug r p.group) :: l
    return {p with around := p.around ++ out ++ inner}
  | .change path t => do
    guard (g.all fun d => apart path d.1)
    let u ← replaceAt t path p.group
    return {p with group := u}
  | .extend ps => do
    guard (p.params.all fun d => decide (d ∈ ps))
    guard (((ps ++ p.locals).map Prod.fst).Nodup)
    return {p with params := ps}
  | .erase => none

structure Keeps (g : Group) (p q : Place) : Prop where
  before : p.leading = q.leading
  decl : p.name = q.name
  target : p.result = q.result
  slots : ∀ b ∈ p.params ++ p.locals, b ∈ q.params ++ q.locals
  group : ∀ d ∈ g, ∀ xs, localTerm d.1 xs q.group = localTerm d.1 xs p.group

theorem Keeps.refl (g p) : Keeps g p p :=
  ⟨rfl,rfl,rfl,fun _ h => h,fun _ _ _ => rfl⟩

theorem Keeps.trans {g p q r} (h : Keeps g p q) (k : Keeps g q r) : Keeps g p r :=
  ⟨h.before.trans k.before,h.decl.trans k.decl,h.target.trans k.target,
   fun b hb => k.slots b (h.slots b hb),fun d hd xs => (k.group d hd xs).trans (h.group d hd xs)⟩

theorem kept {g p q e} (ok : Edit.apply g p e = some q) : Keeps g p q := by
  cases e with
  | erase => contradiction
  | wrap => cases ok; exact ⟨rfl,rfl,rfl,fun _ h => h,fun _ _ _ => rfl⟩
  | duplicate o l r choice =>
    cases choice <;> simp [Edit.apply] at ok
    subst q
    exact ⟨rfl,rfl,rfl,fun _ h => h,fun _ _ _ => rfl⟩
  | change a t =>
    simp [Edit.apply,Option.bind_eq_some_iff,guard, List.all_eq_true] at ok
    obtain ⟨h,u,rep,rfl⟩ := ok
    exact ⟨rfl,rfl,rfl,fun _ h => h,fun d hd xs => untouched rep (h d.1 d.2 hd) xs⟩
  | extend ps =>
    simp [Edit.apply,Option.bind_eq_some_iff,guard, List.all_eq_true] at ok
    obtain ⟨h,_,rfl⟩ := ok
    refine ⟨rfl,rfl,rfl,?_,fun _ _ _ => rfl⟩
    intro b hb
    exact List.mem_append.mpr ((List.mem_append.mp hb).imp (h b.1 b.2) id)

def replay (g : Group) : List Edit → Place → Option Place
  | [], p => some p
  | e :: es, p => (e.apply g p).bind (replay g es)

theorem retained {g es p q} (ok : replay g es p = some q) : Keeps g p q := by
  induction es generalizing p with
  | nil => cases ok; exact .refl _ _
  | cons e es ih =>
    obtain ⟨u,h,k⟩ := Option.bind_eq_some_iff.mp ok
    exact (kept h).trans (ih k)

end AuthorSource.History
