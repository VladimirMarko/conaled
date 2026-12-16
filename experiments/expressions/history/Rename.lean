import Replay

namespace AuthorSource.History
open Auxiliary SquareKit.Internal

def move (xs ys : List String) (i : Nat) :=
  ((xs[i]?).bind fun x => ys.idxOf? x).getD 0

theorem renders {m : Mark} {xs ys : List String} {u v a b}
    (h : m.render xs = some (u,a)) (k : m.render ys = some (v,b)) :
    u.rename (move xs ys) = v := by
  induction m generalizing u v a b with
  | slot x =>
    simp [Mark.render,Option.bind_eq_some_iff] at h k
    obtain ⟨i,hi,rfl,rfl⟩ := h
    obtain ⟨j,hj,rfl,rfl⟩ := k
    have ⟨lt,hx,_⟩ := List.idxOf?_eq_some_iff.mp hi
    simp [CoreSyntax.Expr.rename,move,List.getElem?_eq_getElem lt,hx,hj]
  | fixed n us =>
    simp [Mark.render] at h k
    rw [← h.1, ← k.1]
    rfl
  | app f a hf ha =>
    simp [Mark.render,Option.bind_eq_some_iff] at h k
    obtain ⟨u,l,hu,v,r,hv,rfl,rfl⟩ := h
    obtain ⟨s,_,hs,t,_,ht,rfl,rfl⟩ := k
    simp only [CoreSyntax.Expr.rename,hf hu hs,ha hv ht]

def selected (p : Place) (v : Revision) (r : Route) :=
  (select v.env p.key).bind (focus (p.prefix ++ r))

theorem projection {base p v g d} (ok : accepts base p v g = true) (hd : d ∈ g) :
    ∃ u a, Mark.render p.names d.2 = some (u,a) ∧ selected p v d.1 = some u := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 d hd)).2
  unfold verify at h
  split at h
  · contradiction
  next e os he => exact ⟨e,os,he,((selection_sound h).2.2.2 _ (.head _)).2⟩

theorem transported {base p v w g es q} (ok : check base p v w g es = true)
    (run : replay g es p = some q) :
    ∀ d ∈ g, ∃ u, selected p v d.1 = some u ∧
      selected q w d.1 = some (u.rename (move p.names q.names)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [run] at b
  intro d hd
  obtain ⟨u,_,hu,e⟩ := projection a hd
  obtain ⟨t,_,ht,f⟩ := projection (p := q) (v := w) (base := base) b hd
  exact ⟨u,e,by rw [renders hu ht,f]⟩

/-- The default index in move is unreachable on every old binding. -/
theorem Keeps.owner {g p q i x} (h : Keeps g p q) (old : p.names[i]? = some x) :
    q.names[move p.names q.names i]? = some x := by
  have mem : x ∈ q.names := by
    have ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? old))
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨b,h.slots b hb,eq⟩)
  cases hj : q.names.idxOf? x with
  | none => exact False.elim (List.idxOf?_eq_none_iff.mp hj mem)
  | some j =>
    obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp hj
    have hm : move p.names q.names i = j := by simp [move,old,hj]
    rw [hm]
    exact List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩

theorem nest (a b : Shell) (t : Term) : plug (a ++ b) t = plug a (plug b t) := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [plug,ih]

theorem copies (g : Group) (p : Place) (o l r : Shell) (side : Bool) :
    ((Edit.duplicate o l r (some side)).apply g p).map Place.body =
    some (bind (p.params ++ p.locals) (plug p.around (plug o
      (.app (plug l p.group) (plug r p.group))))) := by
  cases side <;> simp [Edit.apply,Place.body,nest,plug]

end AuthorSource.History
