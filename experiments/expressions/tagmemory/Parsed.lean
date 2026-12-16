import Clients

namespace PolicySearch.Gaps
open LanguageWitnesses

abbrev two := Concat (atom ()) (atom ())
abbrev four := Concat two two

/-- The left branch on two letters matters even though a second parse exists. -/
def parses : LanguageWitnesses.Language Unit := fun w => two w ⊕ (two w ⊕ four w)

def pairParser : Parser two := .concat (.atom ()) (.atom ())

def reader := WitnessTrie.unfold (P := parses)
  (.union pairParser (.union pairParser (.concat pairParser pairParser)))

theorem two_iff (w : List Unit) : Nonempty (two w) ↔ w = [(),()] := by
  constructor
  · rintro ⟨u,v,h,l,r⟩
    rw [← h,l.proof,r.proof]
    rfl
  · rintro rfl
    exact ⟨[()],[()],rfl,⟨rfl⟩,⟨rfl⟩⟩

theorem four_iff (w : List Unit) : Nonempty (four w) ↔ w = [(),(),(),()] := by
  constructor
  · rintro ⟨u,v,h,l,r⟩
    rw [← h,(two_iff u).mp ⟨l⟩,(two_iff v).mp ⟨r⟩]
    rfl
  · rintro rfl
    obtain ⟨l⟩ := (two_iff _).mpr rfl
    exact ⟨[(),()],[(),()],rfl,l,l⟩

theorem recognizes (w : List Unit) : grammar.answer w = true ↔ Nonempty (parses w) := by
  rw [lengths]
  have eq : List.replicate w.length () = w := by
    induction w with
    | nil => rfl
    | cons u w ih => rw [List.length_cons,List.replicate_succ,ih]
  constructor
  · rintro (h|h) <;> rw [h] at eq
    · exact ⟨.inl ((two_iff w).mpr eq.symm).some⟩
    · exact ⟨.inr (.inr ((four_iff w).mpr eq.symm).some)⟩
  · rintro ⟨l|l|r⟩
    · rw [(two_iff w).mp ⟨l⟩];exact .inl rfl
    · rw [(two_iff w).mp ⟨l⟩];exact .inl rfl
    · rw [(four_iff w).mp ⟨r⟩];exact .inr rfl

theorem parsed_exact (n : Nat) : tag.tag (reader n) = cycle.tag (reader n) :=
  (exact_queries recognizes reader).1 n

theorem parsed_residual (n : Nat) (u : List Unit) :
    (tag.tag (reader n)).continueWith u = (cycle.tag (reader n)).continueWith u :=
  (exact_queries recognizes reader).2 n u

end PolicySearch.Gaps
