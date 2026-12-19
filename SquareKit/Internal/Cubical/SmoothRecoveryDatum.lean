import SquareKit.Internal.Cubical.SmoothDatumChange
import SquareKit.Internal.Cubical.SmoothPathInstance

/-! Read the recovery datum of one decoder. Use its mapped computation,
reversed transport and chosen composition, including after restriction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    (D : N.Decoder E)

abbrev base (N : PathCode F) :=
  delta N.marked.reflIndex ≫ Flat.inner N.code.innerCode ≫ N.code.innerCode.display

def node : Node → (δ (F.total.obj here) ⟶ N.code.innerCode.space)
  | .encode .boxPath => (delta N.marked.reflIndex ≫ D.branch.value) ≫ D.based.laws.inv
  | .encode .refl => D.base ≫ D.based.laws.inv
  | .boxRefl => delta N.marked.reflIndex ≫ Flat.inner N.code.innerCode

theorem mapped :
    Segment N.code.innerCode.display (base N) (node D (.encode .boxPath))
      (node D (.encode .refl)) (D.branch.beta.post D.based.laws.inv) := by
  refine ⟨?_, congrArg (· ≫ D.based.laws.inv) D.branch.start,
    congrArg (· ≫ D.based.laws.inv) D.branch.finish⟩
  intro X I t k
  exact (congrArg (fun h => atLabel h (D.branch.beta.val t k)) D.based.laws.inv_over).trans
    (D.branch.vertical t k)

private theorem transport_segment {K : Presheaf.Context.{u+1}}
    {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A}
    {a : Bool → (δ (A.obj here) ⟶ B)} (M : Marked p x q m a)
    {c : Extension (Flat.box p) (Flat.source q a)}
    (d : Flat.Decoded M.point c) (u : d.reflPath = M.reflPath) :
    Segment c.display (delta M.reflIndex ≫ Flat.inner c ≫ c.display)
      (d.reflBox ≫ d.laws.inv) (delta M.reflIndex ≫ Flat.inner c) d.encodeRefl := by
  refine ⟨?_, d.encodeRefl_start, ?_⟩
  · have h : d.encodeRefl.Above c.display
        (Line.const (Flat.raw.map d.reflPath ≫ Flat.inner c ≫ c.display)) :=
      d.encodeRefl_above
    rw [u] at h
    exact @h
  · exact d.encodeRefl_finish.trans (congrArg (fun t => Flat.raw.map t ≫ Flat.inner c) u)

theorem transported :
    Segment N.code.innerCode.display (base N) (node D (.encode .refl))
      (node D .boxRefl) D.based.encodeRefl := by
  have h := transport_segment N.marked D.based D.path
  exact ⟨h.above, h.start.trans (congrArg (· ≫ D.based.laws.inv) D.point), h.finish⟩

def diagonal : Data N.code.innerCode.display (base N) :=
  ⟨node D, _, _, mapped D, transported D⟩

variable {I : Variables.{v}} (r : Maps I (δ (F.total.obj here)) N.code.innerCode.space)

def chosen : Reads (diagonal D) r (composite I) D.recovery.leftBase.path :=
  Reads.comp (A := diagonal D) (r := r) .mapBeta .encodeRefl D.recovery.leftBase

variable {K : Presheaf.Context.{u+1}} (a : PathTerm.Arguments N K)

def specialization :
    Reads ((diagonal D).pre (delta a.left)) (r.pre (delta a.left)) (composite I)
      (D.recovery.leftBase.path.reindex (delta a.left)) :=
  (chosen D r).pre (delta a.left)

theorem read :
    let e := AtType.recover_along D.based.laws D.recovery.branch
    e.line (delta a.left ≫ D.recovery.crisp.datum) =
      (D.recovery.leftBase.reindex (delta a.left)).path := by
  intro e
  refine (e.line_pre D.recovery.crisp.datum (delta a.left)).trans ?_
  exact (congrArg (fun L => Line.reindex L (delta a.left)) D.recovery.crisp.read).trans
    (D.recovery.leftBase.path_reindex (delta a.left)).symm

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
