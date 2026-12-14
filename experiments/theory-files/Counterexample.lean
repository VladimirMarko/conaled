import Examples.TheoryReplay
open SquareKit.FiniteTheory

def source : String := "size 3\nop f 1\nlimit 1 2 3\nmodel A\nf 0 0 0\nmodel B\nf 1 1 1\nmodel C\nf 0 0 0\nobserve coarse 0 0 1\nobserve exact 0 1 2\ncompare ab A B coarse\ncompare bc B C coarse\nvia ac ab bc\ncompare strict A B exact\nprogram pick\nreturn f:x\nprogram old\nlet x f:x\nreturn v\nsubst new old f:v x\n"
example : source = (include_str "route.theory") := rfl

-- A -> B: f under coarse ok
-- B -> C: f under coarse ok
-- A result within limit ok
-- C result within limit ok
theorem verified : Certified source "ac" "pick" :=
  certify source "ac" "pick" (by decide +kernel)

theorem reject_missing (s r p : String) (bad : ¬ Obligations s r p) :
    ¬ Certified s r p := fun h => bad h.evidence

theorem intermediate_fails : ¬ Certified source "ab" "pick" :=
  reject_missing source "ab" "pick" (by decide +kernel)

theorem route_boundary : Certified source "ac" "pick" ∧ ¬ Certified source "ab" "pick" :=
  ⟨verified, intermediate_fails⟩
