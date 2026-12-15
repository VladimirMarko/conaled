import Visible

namespace Frontier
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

def uses : Expr → List Name
  | .const n _ => [n]
  | .proj n _ e => n :: uses e
  | .app f a | .lam _ f a _ | .forallE _ f a _ => uses f ++ uses a
  | .letE _ t a b _ => uses t ++ uses a ++ uses b
  | _ => []

/-- Type, body, mutual group and inductive computation dependencies.
Only use this scan after filtering unsupported records. -/
def children (ci : ConstantInfo) : List Name :=
  uses ci.type ++ match ci with
  | .defnInfo d => d.all ++ uses d.value
  | .thmInfo t => t.all ++ uses t.value
  | .recInfo r => r.all ++ r.rules.flatMap fun rule => rule.ctor :: uses rule.rhs
  | .inductInfo i => i.all ++ i.ctors
  | .ctorInfo c => [c.induct]
  | _ => []

def settled (ps : List Name) : Level → Bool
  | .zero => true
  | .succ u => settled ps u
  | .max u v | .imax u v => settled ps u && settled ps v
  | .param n => decide (n ∈ ps)
  | .mvar _ => false

def admitted (ps : List Name) : Expr → Bool
  | .const _ us => us.all (settled ps)
  | .sort u => settled ps u
  | .app f a | .lam _ f a _ | .forallE _ f a _ => admitted ps f && admitted ps a
  | .letE _ t a b _ => admitted ps t && admitted ps a && admitted ps b
  | .proj _ _ e => admitted ps e
  | .bvar _ | .lit _ => true
  | .fvar _ | .mvar _ | .mdata .. => false

/-- Compare logical declarations from checked environments. This tests
a fragment and its universe names. It does no typechecking. -/
def permitted (ci : ConstantInfo) : Bool :=
  let ok := admitted ci.levelParams
  ok ci.type && match ci with
  | .defnInfo d => decide (d.safety = .safe) && ok d.value
  | .thmInfo t => ok t.value
  | .recInfo r => !r.isUnsafe && r.rules.all (fun rule => ok rule.rhs)
  | .inductInfo i => !i.isUnsafe
  | .ctorInfo c => !c.isUnsafe
  | _ => false

def edges (n : Name) (a : ConstantInfo) : Option (List Name) :=
  if decide (n = a.name) && permitted a then some (children a) else none

def agrees (base live : Snapshot) (ns : List Name) (n : Name) : Bool :=
  match base n, live n with
  | some a, some b =>
    match edges n a with
    | none => false
    | some es => constantEq a b && es.all (fun e => decide (e ∈ ns))
  | _, _ => false

/-- An untrusted producer lists nodes. Roots must be included and every
edge must land in the list or in the client's explicit boundary. -/
def verify (base live : Snapshot) (roots ends nodes : List Name) : Bool :=
  roots.all (fun n => decide (n ∈ nodes)) && nodes.all (agrees base live (nodes ++ ends))

/-- Paths begin at a requested root, even if that root is also in the
boundary. Cycles require no unfolding bound on the proof. -/
inductive Reach (base : Snapshot) (roots ends : List Name) : Name → Prop where
  | root (h : n ∈ roots) : Reach base roots ends n
  | step (p : Reach base roots ends n) (a : base n = some c) (b : edges n c = some es)
      (e : m ∈ es) (fresh : m ∉ ends) : Reach base roots ends m

def Same (base live : Snapshot) (n : Name) : Prop :=
  ∃ c es, base n = some c ∧ live n = some c ∧ edges n c = some es

theorem local_sound {base live : Snapshot} {nodes : List Name} {n : Name}
    (h : agrees base live nodes n = true) :
    ∃ c es, base n = some c ∧ live n = some c ∧ edges n c = some es ∧ ∀ k ∈ es, k ∈ nodes := by
  unfold agrees at h
  split at h
  next a b ha hb =>
    split at h
    · contradiction
    next es ee =>
      obtain ⟨e,k⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain rfl := constantEq_sound e
      exact ⟨a,es,ha,hb,ee,fun _ g => of_decide_eq_true (List.all_eq_true.mp k _ g)⟩
  · contradiction

theorem sound {base live : Snapshot} {roots ends nodes : List Name}
    (h : verify base live roots ends nodes = true) :
    ∀ n, Reach base roots ends n → Same base live n := by
  obtain ⟨r,g⟩ := Bool.and_eq_true _ _ |>.mp h
  have cover : ∀ n, Reach base roots ends n → n ∈ nodes := by
    intro n h
    induction h with
    | root h => exact of_decide_eq_true (List.all_eq_true.mp r _ h)
    | step p a b e fresh ih =>
      obtain ⟨_,_,i,_,j,k⟩ := local_sound (List.all_eq_true.mp g _ ih)
      rw [a] at i
      cases i
      rw [b] at j
      cases j
      exact (List.mem_append.mp (k _ e)).resolve_right fresh
  intro n r
  obtain ⟨c,es,i,j,k,_⟩ := local_sound (List.all_eq_true.mp g _ (cover n r))
  exact ⟨c,es,i,j,k⟩

theorem transfer {base live : Snapshot} {roots ends : List Name}
    (h : ∀ n, Reach base roots ends n → Same base live n) :
    ∀ n, Reach live roots ends n → Reach base roots ends n := by
  intro n p
  induction p with
  | root h => exact .root h
  | step p a b e fresh ih =>
    obtain ⟨c,_,i,j,_⟩ := h _ ih
    rw [a] at j
    cases j
    exact .step ih i b e fresh

theorem equivalent {base live : Snapshot} {roots ends nodes : List Name}
    (h : verify base live roots ends nodes = true) (n : Name) :
    Reach base roots ends n ↔ Reach live roots ends n := by
  have right := transfer (sound h)
  refine ⟨transfer ?_ n, right n⟩
  intro m r
  obtain ⟨c,es,i,j,k⟩ := sound h m (right m r)
  exact ⟨c,es,j,i,k⟩

theorem visible {base live b l : Snapshot} {nodes : List Name}
    (hb : ∀ n ∈ nodes, base n = b n)
    (hl : ∀ n ∈ nodes, live n = l n)
    (roots ends : List Name) :
    verify base live roots ends nodes = verify b l roots ends nodes := by
  have eq (n : Name) (hn : n ∈ nodes) :
      agrees base live (nodes ++ ends) n = agrees b l (nodes ++ ends) n := by
    unfold agrees
    rw [hb n hn, hl n hn]
  unfold verify
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h n hn => (eq n hn) ▸ h n hn, fun h n hn => (eq n hn).symm ▸ h n hn⟩

end Frontier
