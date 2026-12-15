import Examples.WordChain
import Applications.Parallel.PrefixDelta

/-! Keep only a descriptor for instruction lookup after loading the
initial store. The array session is an observation for proofs and costs. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding

variable {M : Type} [Monoid M]

structure Compact (M : Type) where
  src : Source
  users : Users
  table : Store M
  left : Measure M
  right : Measure M
  x : List Bool
  y : List Bool

variable (μ : Bool → M) (s : Compact M)

def Compact.view : Session Bool M :=
  ⟨graph s.src.network,s.src.root,.dynamic s.users,s.table,s.left,s.right,s.x,s.y⟩

structure Correct : Prop where
  exact : Exact (graph s.src.network) s.users
  fixed : Fixed (seeds s.left s.right) s.table (graph s.src.network)
  l : s.left = measureOf μ s.x
  r : s.right = measureOf μ s.y

def loadSource (d : Source) (x y : List Bool) : Compact M :=
  let l := measureOf μ x
  let r := measureOf μ y
  let net := d.network
  ⟨d,directory (graph net),load (seeds l r) net,l,r,x,y⟩

theorem correct_loadSource (d : Source) (x y : List Bool) :
    Correct μ (loadSource μ d x y) :=
  ⟨Ranked.exact (ranked d.network),fixed_load _ _,rfl,rfl⟩

def Compact.info :=
  Sparse.value (seeds s.left s.right) s.table (pin (s.src.middle+2) s.src.root)

def Compact.get (i : Nat) :=
  if i < s.info.width then
    descendAt (seeds s.x s.y) (seeds s.left s.right) s.src.read s.table
      (s.src.middle+2) (pin (s.src.middle+2) s.src.root) i
  else (none,0)

theorem Compact.info_eq : s.info = s.view.info := by
  unfold info Session.info view
  rw [size_graph]

theorem Compact.get_eq (i : Nat) : s.get i = s.view.get i := by
  rw [get,info_eq,Session.get,show s.src.read = _ from funext s.src.read_eq]
  unfold view descend
  rw [size_graph]

variable {μ s}

theorem Correct.matches_compiler (h : Correct μ s) :
    Matches μ s.view (bind s.src.code s.x s.y) := by
  rw [Rebinding.bind,Source.build_eq]
  exact ⟨rfl,rfl,.inl ⟨_,rfl,h.exact⟩,h.fixed,h.l,h.r,rfl,rfl⟩

theorem Correct.lookup (h : Correct μ s) (i : Nat) :
    s.info = ((bind s.src.code s.x s.y).fresh μ).info ∧
    s.get i = ((bind s.src.code s.x s.y).fresh μ).get i :=
  ⟨s.info_eq.trans h.matches_compiler.info_eq,(s.get_eq i).trans (h.matches_compiler.get_eq i)⟩

variable [DecidableEq M]

def rebind (μ : Bool → M) (s : Compact M) (x y : List Bool) :=
  let l := measureOf μ x
  let r := measureOf μ y
  let q := pending s.users (changed s.left l) (changed s.right r)
  let u := runAt s.src.read (seeds l r) s.users false (s.src.middle+2) s.table q.1
  ({s with left := l,right := r,x,y,table := u.1},u.2,q.2)

theorem rebind_eq (μ : Bool → M) (s : Compact M) (x y : List Bool) :
    ((rebind μ s x y).1.view,(rebind μ s x y).2) = change μ s.view x y := by
  unfold rebind change Compact.view
  rw [show s.src.read = _ from funext s.src.read_eq]
  simp only [repair,size_graph]

theorem Correct.rebind (h : Correct μ s) (x y : List Bool) :
    Correct μ (Chain.rebind μ s x y).1 ∧
      (Chain.rebind μ s x y).2.1.length ≤ s.src.middle+2 := by
  have ok := h.matches_compiler.change x y
  rw [← rebind_eq] at ok
  exact ⟨⟨h.exact,ok.1.fixed,rfl,rfl⟩,ok.2.trans_eq (size_graph s.src.network)⟩

end StackMachine.Wiring.Incremental.Chain
