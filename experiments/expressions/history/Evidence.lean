import After

namespace AuthorSource.History

/-- The protected item here is the whole application in the omitted
endpoint of the pointwise proof. It stays together with the crossing. -/
theorem pointwise_fill {base p v w es}
    (h : check base p v w Across.fill es = true) :
    let r := Across.leg ++ Requests.head 4 ++ [.arg]
    ∃ q u, replay Across.fill es p = some q ∧ Keeps Across.fill p q ∧
      selected p v r = some u ∧
      selected q w r = some (u.rename (move p.names q.names)) ∧
      Seen w.env w.full q.key (q.prefix ++ r) (.app (.slot "a") (.slot "t")) := by
  obtain ⟨_,q,run,k,ok⟩ := sound h
  have mem : (Across.leg ++ Requests.head 4 ++ [.arg],Mark.app (.slot "a") (.slot "t")) ∈
      Across.fill := List.mem_append_right _ (.head _)
  obtain ⟨u,a,b⟩ := transported h run _ mem
  exact ⟨q,u,run,k,a,b,(ok.matched _ mem).2⟩

/-- Changing an unselected sibling cannot explain changing the protected u. -/
theorem left_witness {base p q v w} {e : RevisionEdit}
    (ok : e.verify base p v w Predicate.claims = true)
    (run : e.run Predicate.claims p = some q) :
    let r := Predicate.left ++ [.arg]
    (∃ t, replay Predicate.claims e.script p = some t ∧ t.prefix = q.prefix ∧
      t.group = q.group) ∧
    Seen w.env w.full q.key (q.prefix ++ r) (.slot "u") := by
  obtain ⟨t,h,_,a,b,_⟩ := RevisionEdit.link run
  have mem : (Predicate.left ++ [.arg], Mark.slot "u") ∈ Predicate.claims :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  exact ⟨⟨t,h,a,b⟩,((RevisionEdit.accepted ok run).2.1.matched _ mem).2⟩

end AuthorSource.History
