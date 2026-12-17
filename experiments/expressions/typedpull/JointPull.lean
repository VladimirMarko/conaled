import Measure
import Applications.Optimization.Joint

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull.JointPull
open FirstOrderCompiler StackMachine Optimization.Joint

inductive Version where
  | full | reduced | handwritten
  deriving DecidableEq
open Version

structure Receipt where
  route : List Bool
  cost : Nat
  state : List Nat
  deriving DecidableEq, Repr

def inspect {s t : Ty} (i : Image s t) : Receipt :=
  let b := i.tick.execute denote test (((),i.beginAt),())
  ⟨b.2.route,b.2.cost,cells (result s t) b.1.1⟩

def bill : Version → Receipt
  | .full => inspect (generate (baseline none).base)
  | .reduced => inspect (generate (baseline none).selected)
  | .handwritten => inspect (s := two) (t := two)
      ⟨Ordinary.startCode,(Ordinary.programBody 2 3).emit []⟩

def large : Receipt := ⟨[false,false],105,[1,0,0,0,1,0,0,1,0]⟩
def small : Receipt := ⟨[false,false],91,[1,0,0,1,0,1,0]⟩

theorem full_bill : bill full = large := by rfl
theorem reduced_bill : bill reduced = small := by rfl
theorem ordinary_bill : bill handwritten = large := by rfl

def accepts (route : List Bool) (keepFull : Bool) (cap : Nat) (x : Version) : Bool :=
  let b := bill x
  b.route == route && b.cost ≤ cap &&
    (!keepFull || b.state == large.state)

abbrev allowed := accepts [false,false]

theorem other_branch (x : Version) : accepts [true,false] false 105 x = false := by
  cases x <;> unfold accepts <;> simp only [full_bill,reduced_bill,ordinary_bill] <;> decide

def scope : List Version := [full,reduced,handwritten]
def cost (x : Version) := (bill x).cost

/-- Independent enumeration by constructor, including the ordinary control. -/
theorem tight (x : Version) : allowed false 91 x = true ↔ x = reduced := by
  cases x <;> unfold allowed accepts <;> simp only [full_bill,reduced_bill,ordinary_bill] <;> decide

theorem denied (x : Version) : allowed true 91 x = false := by
  cases x <;> unfold allowed accepts <;> simp only [full_bill,reduced_bill,ordinary_bill] <;> decide

theorem choose : search scope (allowed false 91) cost 3 = .found reduced := by
  simp only [search,scope,List.take_succ_cons,List.take_zero,List.filter_cons,
    List.filter_nil,tight]
  rfl

theorem cannot_mix : search scope (allowed true 91) cost 3 = .excluded :=
  (excluded _ _ _ _).mpr ⟨by decide,fun x _ => denied x⟩

theorem relax : allowed true 105 handwritten = true ∧
    search scope (allowed true 105) cost 3 = .found full := by
  unfold search
  simp only [scope,List.take_succ_cons,List.take_zero,List.filter_cons,List.filter_nil,
    allowed,accepts,full_bill,reduced_bill,ordinary_bill]
  constructor <;> rfl

end StreamBlocks.Pull.JointPull
