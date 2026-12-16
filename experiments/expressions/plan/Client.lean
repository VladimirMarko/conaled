import Checked
open AuthorSource NamedRows ScopedFamily SquareKit.Author AuthorText Lean

theorem claimed (n : Name) (e : Lean.Expr) (h : (n,e) ∈ authored picked ++ requests picked) :
    (combined n).bind (·.value? true) = some e := by
  apply value_of_agrees
  rw [List.mem_append] at h
  exact h.elim (List.all_eq_true.mp written _) (List.all_eq_true.mp emitted _)

theorem listed_of {rs : List Row} {es : List Entry}
    (ok : rs.all (fun r => es.any fun
    | .declare x false ty (some body) =>
        decide ((Entry.declare x false ty (some body)).key.2 = r.name)
    | _ => false) = true) :
    ∀ r ∈ rs, ∃ x ty body,
    Entry.declare x false ty (some body) ∈ es ∧
      (Entry.declare x false ty (some body)).key.2 = r.name := by
  intro r hr
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok r hr)
  split at h <;> first | contradiction | exact ⟨_,_,_,he,of_decide_eq_true h⟩

theorem listed : ∀ r ∈ picked, ∃ x ty body,
    Entry.declare x false ty (some body) ∈ Live.entries ∧
      (Entry.declare x false ty (some body)).key.2 = r.name :=
  listed_of (by decide +kernel)

theorem certified :
    readFile requested.toUTF8 = some Live.entries ∧ Corresponds base combined [] Live.entries ∧
    (∀ r ∈ picked, ∃ x ty body, Entry.declare x false ty (some body) ∈ Live.entries ∧
      (Entry.declare x false ty (some body)).key.2 = r.name) ∧
    (∀ n e, (n,e) ∈ authored picked ++ requests picked →
      (combined n).bind (·.value? true) = some e) ∧
    Realizes picked (.use root) chosen ∧
    ∀ (t : Tree 0), Realizes picked (.use root) t →
      ∀ (s : Tail) (x y : Word) (z : StackOf s),
        user_run user_example s x y z =
          ((Plan.mk t (quoteHandler user_active)).value List.append x y, z) :=
  ⟨parsed, corresponding, listed, claimed, Proof.AuthorText.user_example,
    fun _ => runs Proof.AuthorText.user_example⟩
#print axioms certified
