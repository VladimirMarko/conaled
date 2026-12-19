import Examples.PassOrigins
import Examples.PartitionVisits

/-! Observing each original use requires grouping all copies. -/
noncomputable section

namespace PacketOrigins.Control
open Applications.AD.Scalar Applications.AD.Scalar.Origin Applications.Containers.OpenTerm
open Examples.PassOrigins

theorem copied (x : Bool → ℝ) (i : Bool) (j : Addr product) :
    through source (fun _ => product) x i j =
        through target (fun _ => product) x i j ∧
    through source (fun _ => product) x i j =
        (eval realOps product x + eval realOps product x) * weightAt product x j := by
  have h : through source (fun _ => product) x i j =
      through target (fun _ => product) x i j :=
    copies (Origin.inline product twice) (fun _ => product) x i j
  refine ⟨h,?_⟩
  rw [h,through_eq,attribution]
  cases i <;> rfl

theorem grouped (x : Bool → ℝ) (i : Bool) :
    group source x i = if i then x false + x false else x true + x true :=
  (transport (Origin.inline product twice) x i).trans (attribution x i)

open Applications.Containers Applications.Containers.Visits
open Applications.AD Applications.AD.DualTower Examples.MixedPartitions Examples.PartitionVisits
open OrderedFinpartition Classical SquareKit.SmoothAlgebra
attribute [local instance] Stage.ring Stage.scalar Stage.smooth

theorem missed :
    (∑ w : Fin 2 → Fin 1, ∑ p : Grouping w, contribution square z id p.1 (label w p)) -
      (∑ l : Fin (atomic 2).length ↪ Fin 1, contribution square z id (atomic 2) l) =
    contribution square z id (atomic 2) (fun _ => 0) := by
  have : IsEmpty (Fin (atomic 2).length ↪ Fin 1) :=
    ⟨fun l => (by decide : (0:Fin 2) ≠ 1)
      (l.injective (Subsingleton.elim _ _))⟩
  rw [Examples.PartitionVisits.total, Finset.sum_of_isEmpty, sub_zero, double_visit]

def before := letE product ignored
def middle := ignored.subst (inlineArg product)

/-- Inlining discards the unused definition. Sharing can introduce it
again, although no intermediate address carries its first label. -/
theorem empty_middle :
    Preserves id before middle ∧ Preserves id middle before ∧ Preserves id before before ∧
    false ∈ ports before ∧ false ∉ ports middle := by
  have forward : Preserves id before middle := Origin.inline product ignored
  have back : Preserves id middle before := Origin.share product ignored
  exact ⟨forward,back,Origin.compose forward back,by decide,by decide⟩

end PacketOrigins.Control
