import SquareKit.Internal.Cubical.SmoothMotiveSyntax
import SquareKit.Internal.Cubical.SmoothRecoveryDatum

/-! Interpret each endpoint over the generic path telescope. Its
diagonal is a term of the datum grammar at the generic first point. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Datum
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    (D : N.Decoder E) {U V : Scope.{v}} {i j : Node}

abbrev triples (N : PathCode F) := δ ((paths N.t N.ends).obj here)
abbrev target (N : PathCode F) := Flat.inner N.code.innerCode ≫ N.code.innerCode.display
abbrev Value (N : PathCode F) := triples N ⟶ N.code.innerCode.space

structure Typed (i : Node) (z : Value N) : Prop where
  over : z ≫ N.code.innerCode.display = target N
  diagonal : delta N.marked.reflIndex ≫ z = node D i

structure Valuation (U : Scope.{v}) where
  heads : ∀ {i}, U.heads i → Value N
  lines : Maps U.lines (δ (F.total.obj here)) N.code.innerCode.space
  typed : ∀ {i} (x : U.heads i), Typed D i (heads x)
  valid : Valid (Datum.diagonal D) lines

variable {D} (r : Valuation D U)

def eval : Term U.heads i → Value N
  | .var x => r.heads x
  | .box => Flat.inner N.code.innerCode
  | .encodeBoxPath => D.branch.value ≫ D.based.laws.inv

theorem eval_typed (t : Term U.heads i) : Typed D i (eval r t) := by
  cases t with
  | var x => exact r.typed x
  | box => exact ⟨rfl, rfl⟩
  | encodeBoxPath =>
    refine ⟨?_, (Category.assoc _ _ _).symm⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (D.branch.value ≫ ·) D.based.laws.inv_over).trans D.branch.over)

variable (a : Input U i j)

def ends : Bool → Value N := Bool.rec (eval r a.left) (eval r a.right)

theorem along : Along N.code.innerCode.display (target N) (ends r a) := by
  constructor
  intro b
  cases b
  · exact (eval_typed r a.left).over
  · exact (eval_typed r a.right).over

theorem at_diagonal (b : Bool) :
    delta N.marked.reflIndex ≫ ends r a b = node D (Bool.rec i j b) := by
  cases b
  · exact (eval_typed r a.left).diagonal
  · exact (eval_typed r a.right).diagonal

variable (f : Substitution U V) (s : Valuation D V)

structure Acts : Type (max (u+1) v) where
  heads : ∀ {i} (x : U.heads i), eval s (f.heads x) = r.heads x
  lines : ∀ {l k} (x : U.lines l k),
    Reads (Datum.diagonal D) s.lines (f.lines x) (r.lines.value x)

theorem act : ∃ r : Valuation D U, Nonempty (Acts r f s) := by
  obtain ⟨w, v, ⟨h⟩⟩ := assignment f.lines N.code.innerCode.filled s.valid
  exact ⟨⟨fun x => eval s (f.heads x), w, fun x => eval_typed s (f.heads x), v⟩,
    ⟨⟨fun _ => rfl, h⟩⟩⟩

variable {r f s} (h : Acts r f s)
include h in
theorem eval_subst (t : Term U.heads i) : eval s (t.subst f) = eval r t := by
  cases t with
  | var x => exact h.heads x
  | box | encodeBoxPath => rfl

include h in
theorem ends_subst : ends s (a.subst f) = ends r a := by
  funext b
  cases b
  · exact eval_subst h a.left
  · exact eval_subst h a.right

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
