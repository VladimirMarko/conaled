import SquareKit.Internal.Cubical.SmoothMappingOperations
import SquareKit.Internal.Cubical.SmoothDescendedNaturality
import Examples.SmoothFlatNerve

/-! Extend arbitrary cubical families of branches and read them back at
two successive substitutions, including an interval parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothMappingTypes
open CategoryTheory SquareKit.Cubical SmoothModes Mapping Presheaf Points
universe u
variable {K B : Context.{u}} {C : Ordinary.{u}} (p : B ⟶ K) {q : C ⟶ δ K}
    (Q : LocalOperations q) {S T U : Over K} (g : T ⟶ S) (h : U ⟶ T)
    (z : arguments p S ⟶ points (Over.mk q))

def lift := (branch p q S).symm z ≫ backward p Q

theorem twice :
    (branch p q U (h ≫ g ≫ lift p Q z ≫ forward p q)).left =
      param h p ≫ param g p ≫ z.left := by
  rw [lift, Category.assoc _ (backward p Q), (comparison p Q).1, Category.comp_id,
    branch_pre, branch_pre, Equiv.apply_symm_apply]

open SmoothFlatNerve (filled patch)
open SmoothPointPatch (nerve)
open SmoothIndexedTree (constantNerve)
open CartesianHigherSeparation (nontrivial)

abbrev π := terminalSub nerve
def localNerve : LocalOperations SmoothFlatNerve.p := ⟨_, filled nontrivial, patch⟩
abbrev nativeSource := (sourceStages π localNerve (constantNerve 1).compose_lawful).lawful here
abbrev nativeTarget := (targetStages π localNerve (constantNerve 1).compose_lawful).lawful here
abbrev triangle := Points.left_triangle (constantNerve nontrivial).compose_lawful
abbrev recovery := comparison π localNerve

abbrev lineParameter := Over.mk (terminalSub (total (interval terminal.{0})))
def generator : arguments π lineParameter ⟶ points (Over.mk SmoothFlatNerve.p) :=
  Over.homMk (Limits.pullback.fst lineParameter.hom π ≫
    Box.stagePath (SmoothFlatNerve.loop nontrivial) here ≫ SmoothFlatNerve.send.app here)
    ((terminal_unique _).trans (terminal_unique _).symm)

theorem loop_recovery :
    branch π SmoothFlatNerve.p lineParameter
      (lift π localNerve generator ≫ forward π SmoothFlatNerve.p) = generator := by
  rw [lift, Category.assoc, (comparison π localNerve).1, Category.comp_id, Equiv.apply_symm_apply]
end Examples.SmoothMappingTypes
