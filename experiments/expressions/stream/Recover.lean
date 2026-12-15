import See

namespace PrefixTrial
open LanguageWitnesses

def size (p : ParsedWord T) := p.1.length

theorem size_injective : Function.Injective size := by
  rintro ⟨u,p⟩ ⟨v,q⟩
  change epsilon u ⊕ atom false u at p
  change epsilon v ⊕ atom false v at q
  rcases p with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩ <;> rcases q with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩ <;> intro h <;>
    first | rfl | contradiction

theorem record_injective {w : Bits} {b c : Bool} {p q : U w}
    (h : record b p = record c q) : b = c ∧ p = q := by
  have parts := Record.mk.inj h
  have eq : p.leftParse.val = q.leftParse.val :=
    List.map_injective_iff.mpr size_injective parts.2.1
  have last : (⟨p.rightWord,p.rightParse⟩ : ParsedWord T) = ⟨q.rightWord,q.rightParse⟩ :=
    size_injective parts.2.2
  refine ⟨parts.1,?_⟩
  change Concat (Star T) T w at p q
  rcases p with ⟨_,_,_,⟨xs,rfl⟩,r⟩
  rcases q with ⟨_,_,_,⟨ys,rfl⟩,s⟩
  change xs = ys at eq
  subst ys
  cases last
  rfl

theorem inspect_injective {w : Bits} : Function.Injective (inspect (w := w)) := by
  rintro (⟨p|p⟩|h) (⟨q|q⟩|k) e <;> try contradiction
  all_goals first
    | exact congrArg Decision.no (funext fun p => False.elim (h p))
    | obtain ⟨e,rfl⟩ := record_injective (Option.some.inj e)
      first | rfl | contradiction

end PrefixTrial
