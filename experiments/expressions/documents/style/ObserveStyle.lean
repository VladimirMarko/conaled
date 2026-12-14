import Styles

namespace Style
open Edit

def see (p : Edit) (d : Doc) := (run p d).1
def printed (p : Edit) (b : Bool) := see p ([],b)

theorem factor (p : Edit) (d : Doc) : see p d = d.1 ++ printed p d.2 := by
  have h := congrArg Prod.fst (prepend p d.1 ([],d.2))
  simpa [see,printed] using h

theorem uniform_size (p : Edit) (b : Bool) : (printed p b).length = stamps p := by
  simpa [printed,see] using size p ([],b)

theorem single (p : Edit) :
    Function.Injective (see p) ↔ printed p false ≠ printed p true := by
  constructor
  · intro h eq
    have bad : (([],false) : Doc) = ([],true) := h eq
    cases bad
  · intro h x y eq
    rw [factor,factor] at eq
    obtain ⟨a,b⟩ := List.append_inj' eq
      ((uniform_size p _).trans (uniform_size p _).symm)
    refine Prod.ext a ?_
    cases u : x.2 <;> cases v : y.2 <;> rw [u,v] at b
    · exact (h b).elim
    · exact (h b.symm).elim

theorem one_stamp : Function.Injective (see stamp) :=
  (single stamp).mpr (by decide)

example : ¬Function.Injective (see skip) := by rw [single]; exact fun h => h rfl

theorem suffixes (x y : Doc) : (∀ p, see p x = see p y) ↔ x = y :=
  ⟨fun h => one_stamp (h stamp),fun h _ => h ▸ rfl⟩

theorem hidden (k l : Nat) (x y : Stored) :
    (∀ p, (store k p x).1.reverse = (store l p y).1.reverse) ↔ decode x = decode y := by
  rw [← suffixes]
  have showResult (n : Nat) (r : Stored) (p : Edit) :
      (store n p r).1.reverse = see p (decode r) := congrArg Prod.fst (simulation n p r)
  simp only [showResult]

theorem without_stamp (x y : Doc) :
    (∀ p, stamps p = 0 → see p x = see p y) ↔ x.1 = y.1 := by
  refine ⟨fun h => h skip rfl,?_⟩
  intro h p no
  have empty (b) : printed p b = [] :=
    List.length_eq_zero_iff.mp ((uniform_size p b).trans no)
  rw [factor,factor,empty,empty,h]

theorem length_only (x y : Doc) :
    (∀ p, (see p x).length = (see p y).length) ↔ x.1.length = y.1.length := by
  refine ⟨fun h => h skip,?_⟩
  intro h p
  simp only [see,size,h]

end Style
