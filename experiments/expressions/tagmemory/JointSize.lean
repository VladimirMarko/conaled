import Clients

namespace PolicySearch.Gaps

def view (w : List Unit) : Option Bool :=
  if grammar.answer w then some (tag.answer w) else none

def label (i : Fin 6) : Option Bool :=
  if i.val = 2 then some false else if i.val = 4 then some true else none

theorem six (w : List Unit) :
    label (w.foldl grammar.next grammar.start) = view w := by
  have eq : (w.foldl grammar.next grammar.start).val = min w.length 5 := by
    have same : w = List.replicate w.length () := by
      induction w with
      | nil => rfl
      | cons u w ih =>
        rw [List.length_cons,List.replicate_succ,← ih]
    exact (congrArg (fun v => (v.foldl grammar.next grammar.start).val) same).trans
      (saturated 5 _ _)
  unfold label
  rw [eq]
  simp only [view,grammar,tag,count,Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> simp_all <;> omega

theorem joint_lower {Z : Type} [Fintype Z] (start : Z) (step : Z → Unit → Z)
    (read : Z → Option Bool)
    (ok : ∀ w : List Unit, read (w.foldl step start) = view w) : 6 ≤ Fintype.card Z := by
  have test : ∀ i j : Fin 6, i ≠ j → ∃ k : Fin 5,
      view (List.replicate i.val () ++ List.replicate k.val ()) ≠
      view (List.replicate j.val () ++ List.replicate k.val ()) := by decide +kernel
  rw [← Fintype.card_fin 6]
  apply Fintype.card_le_of_injective (fun i : Fin 6 => (List.replicate i.val ()).foldl step start)
  intro i j h
  by_contra neq
  obtain ⟨k,hk⟩ := test i j neq
  apply hk
  dsimp only at h
  rw [← ok,← ok,List.foldl_append,List.foldl_append,h]

end PolicySearch.Gaps
