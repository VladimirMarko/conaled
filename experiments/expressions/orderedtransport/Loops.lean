import First

namespace Passage.Loops

def chart : Chart Unit Bool := ⟨fun _ => (), fun _ => ()⟩

def written : List (Line Unit Bool) := [⟨.via "v" true false, none⟩]

def expanded : List (Line Unit Bool) :=
  [⟨.single true, some ()⟩, ⟨.single false, none⟩]

def reverse : List (Line Unit Bool) := [⟨.via "v" false true, none⟩]

def request : Request Bool := ⟨[true, false], 0, ⟨true, some "v"⟩⟩

private theorem grouped : check request () () chart ["v"] written := by decide

private theorem twice :
    chart.Reads ["v"] () (written ++ written) () := by
  have h := (check_iff.mp grouped).1
  exact h.append h

theorem second_call :
    ∃ pre rest b k, written ++ written = pre ++ ⟨.via "v" true b, k⟩ :: rest ∧
      (visits pre).length = 2 := by
  have accepted : check ⟨[true, false, true, false], 2, ⟨true, some "v"⟩⟩
      () () chart ["v"] (written ++ written) :=
    check_iff.mpr ⟨twice, rfl, rfl⟩
  exact visible_call (check_iff.mp accepted).2.2

private theorem same_labels :
    (visits written).map Visit.label = (visits expanded).map Visit.label := rfl

private theorem lost_group :
    chart.resolve ["v"] () expanded = some () ∧
    first (visits written) (visits expanded) = some 0 ∧
    check request () () chart ["v"] expanded = false := by decide

private theorem order_matters :
    chart.resolve ["v"] () reverse = some () ∧
    first request.order ((visits reverse).map Visit.label) = some 0 ∧
    check request () () chart ["v"] reverse = false := by decide

private theorem absent : chart.resolve [] () written = none := by decide

private theorem wrong_annotation :
    (Chart.mk (fun _ : Nat => 0) (fun _ => 1)).resolve [] 0 [⟨.single 3, some 0⟩] =
      none := by decide

private theorem disconnected :
    (Chart.mk (fun _ : Nat => 0) (fun _ => 1)).resolve ["v"] 0 [⟨.via "v" 1 2, none⟩] =
      none := by decide

open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference
variable {V : Type} {Ξ : List (Declaration V)} {Γ A B u : Expression V}
  (d : Assignment Ξ Γ A B chart)
  (hu : Derives Ξ (.has (.tm Γ (d.fiber ())) u))

noncomputable def checked := certify d grouped hu

theorem exact_order : checked d hu =
    d.family.transport (d.point ()) (d.point ()) (d.path false)
      (d.family.transport (d.point ()) (d.point ()) (d.path true) hu) := rfl

end Passage.Loops
