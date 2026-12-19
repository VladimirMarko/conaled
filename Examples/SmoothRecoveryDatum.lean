import Examples.SmoothPathInstance
import SquareKit.Internal.Cubical.SmoothRecoveryDatum

/-! Supply both pieces of the datum by substitution. Check the chosen
square and the line read from induction after changing the point twice. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothRecoveryDatum
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Datum

inductive Pieces : Variables where
  | first : Pieces (.encode .boxPath) (.encode .refl)
  | second : Pieces (.encode .refl) .boxRefl

abbrev Closed : Variables := fun _ _ => Empty
def fill : Assignment Pieces Closed
  | _, _, .first => .mapBeta
  | _, _, .second => .encodeRefl

def body : Expr Pieces (.encode .boxPath) .boxRefl :=
  .comp (.var Pieces.first) (.var Pieces.second)

theorem instantiate : body.subst fill = composite Closed := rfl

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)

abbrev empty (N : PathCode F) : Maps Closed (δ (F.total.obj here)) N.code.innerCode.space :=
  ⟨fun x => nomatch x⟩

def pieces : Maps Pieces (δ (F.total.obj here)) N.code.innerCode.space where
  value x := by
    cases x with
    | first => exact (Datum.diagonal D).mapped
    | second => exact (Datum.diagonal D).transport

-- The compiler panics in ExplicitBoxing on this decoder-indexed witness in Lean 4.35.
noncomputable def inputs : ∀ {i j} (x : Pieces i j),
    Reads (Datum.diagonal D) (empty N) (fill x) ((pieces D).value x)
  | _, _, .first => .mapBeta
  | _, _, .second => .encodeRefl

def openBody : Reads (Datum.diagonal D) (pieces D) body D.recovery.leftBase.path :=
  Reads.comp (A := Datum.diagonal D) (r := pieces D)
    (.var Pieces.first) (.var Pieces.second) D.recovery.leftBase

theorem substituted : (openBody D).subst fill (inputs D) = chosen D (empty N) := rfl

variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} (a : PathTerm.Arguments N K)
theorem commute :
    ((openBody D).pre (delta a.left)).subst fill (s := (empty N).pre (delta a.left))
      (fun x => (inputs D x).pre (delta a.left)) = specialization D (empty N) a :=
  ((openBody D).pre_subst fill (s := empty N) (delta a.left) (inputs D)).symm

theorem endpoints :
    Segment N.code.innerCode.display (delta a.left ≫ Datum.base N)
      (delta a.left ≫ node D (.encode .boxPath)) (delta a.left ≫ node D .boxRefl)
      (D.recovery.leftBase.path.reindex (delta a.left)) :=
  (specialization D (empty N) a).typed (Valid.pre (r := empty N) (delta a.left) (fun x => nomatch x))

theorem loop :
    ∃ L, Nonempty (Reads (Datum.diagonal D) (empty N)
      ((body.comp body.symm).subst fill) L) := by
  have o : Valid (Datum.diagonal D) (empty N) := fun x => nomatch x
  obtain ⟨r, v, ⟨h⟩⟩ := assignment fill N.code.innerCode.filled o
  obtain ⟨L, ⟨b⟩⟩ := evaluate v N.code.innerCode.filled (body.comp body.symm)
  exact ⟨L, ⟨b.subst fill (s := empty N) h⟩⟩

theorem restrict_twice {T : Ordinary.{u+1}} (g : T ⟶ δ K) :
    (specialization D (empty N) a).pre g = (chosen D (empty N)).pre (g ≫ delta a.left) :=
  (chosen D (empty N)).pre_paste _ _

open SmoothPathInstance
variable {X : Ordinary.{u+1}} (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes))
    (η : Env F ρ B (stage SmoothOpenCode.A.flat.flat))
    (w : PathTerm.Maps N K Unit) (o : PathTerm.Valid ρ B η last w)

theorem twice :
    let a := successive ρ B η w o
    let b := direct ρ B η w o
    let e := AtType.recover_along D.based.laws D.recovery.branch
    (D.recovery.leftBase.reindex (delta a.left)).square =
      (D.recovery.leftBase.reindex (delta b.left)).square ∧
    e.line (delta a.left ≫ D.recovery.crisp.datum) =
      (D.recovery.leftBase.reindex (delta b.left)).path ∧
    e.line ((a.recoveryBeta D).atEnd true) = (D.recovery.leftBase.reindex (delta b.left)).path := by
  intro a b e
  have h : a = b := agree ρ B η w o
  rw [h]
  refine ⟨rfl, Datum.read D b, ?_⟩
  exact (e.line_pre (D.recovery.crisp.term.beta.atEnd true) (delta b.left)).trans
    ((congrArg (fun L => Line.reindex L (delta b.left)) D.recovery.crisp.compute.2).trans
      (D.recovery.leftBase.path_reindex (delta b.left)).symm)

end Examples.SmoothRecoveryDatum
