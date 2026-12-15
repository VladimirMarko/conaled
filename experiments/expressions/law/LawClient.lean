import Recovered

namespace SuppliedLaw
open SquareKit.Author AuthorText ScopedFamily

theorem execution (s : Tail) (x y : Word) (z : StackOf s) :
    user_run user_example s x y z = (plan.value List.append x y, z) :=
  Installed.execution installed s x y z

/-- The ordinary proof already works on arbitrary raw terms. Recovery also
identifies the exact lowered code and the independently read tree. -/
theorem all_terms (e : user_Term) (s : Tail) (x y : Word) (z : StackOf s) :
    user_run e s x y z = (user_direct e x y, z) :=
  user_verified e s x y z

theorem correspondence {base live bytes tree}
    (h : checkWith selectProgram base live bytes = .ok tree) (picked : tree = chosen) :
    ∃ es, AuthorSource.readFile bytes = some es ∧ AuthorSource.Corresponds base live [] es ∧
      selectProgram es = .ok tree ∧ user_example = Installed.encode tree ∧
      user_lower user_example = plan.code ∧
      ∀ (s : Tail) (x y : Word) (z : StackOf s),
        user_direct user_example x y = plan.value List.append x y ∧
        user_run user_example s x y z = (plan.value List.append x y, z) := by
  obtain ⟨es, src, agree, found⟩ := checkWith_sound h
  subst tree
  exact ⟨es, src, agree, found, installed.program, Installed.lowering installed,
    fun i u v w => ⟨Installed.direct installed u v, execution i u v w⟩⟩

#print axioms all_terms
#print axioms correspondence
end SuppliedLaw
