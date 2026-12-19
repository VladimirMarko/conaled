import Examples.SmoothOpenVariable

/-! Specialize the named decoder to a free Code variable, then to
code-refl. Compare the computation at an arbitrary boxed path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOpenDecode
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm
  SmoothOpenCode SmoothOpenVariable IndexedTree Points StageFilling Vertical Recenter
universe u

theorem actual : PathCode.Realized (F := flatCodes.{u}) Types.own :=
  PathCode.realize (F := flatCodes.{u}) Types.own Types.small

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (A : Unit → (K ⟶ F.codes))

theorem open_second (η : Env F ρ A middle) (w : Maps N X Unit) (o : Valid ρ A η midway w) :
    let z := PathCode.decoded D ρ A η w (.var ())
    let L := PathCode.recovery D ρ A η w (.var ())
    z ≫ Flat.pairPaths F.family = argsAt ρ A η ((CodeTerm.var (Γ := middle) ()).boundary midway) ∧
    L.atEnd false = z ≫ D.laws.inv ∧ L.atEnd true = PathCode.read D ρ A η w (.var ()) := by
  intro z L
  constructor
  · exact PathCode.decoded_over D ρ A η w (.var ()) (P := midway) o
  · exact PathCode.recover D ρ A η w (.var ())

theorem close_second (ζ : Env F ρ A finish) :
    let γ := Sub.act F ρ A ζ secondTyped
    let c := close.act ρ A ζ (PathCode.reflexivity D) (empty N X)
    let m := free.subst keep
    PathCode.decoded D ρ A ζ (empty N X) (m.subst close) =
      PathCode.decoded D ρ _ γ c m ∧
    PathCode.recovery D ρ A ζ (empty N X) (m.subst close) =
      PathCode.recovery D ρ _ γ c m :=
  PathCode.decoded_subst D ρ (free.subst keep) A ζ (empty N X) close

theorem at_path (p : X ⟶ Flat.raw.obj (paths N.t N.ends)) :
    let w := p ≫ Flat.inner N.code.innerCode ≫ N.code.outerCode.unit
    w ≫ D.decode = p ≫ D.branch.value ≫ D.along ∧
    D.laws.left.reindex w = (D.recovery.crisp.line.reindex p).post N.code.outerCode.unit := by
  intro w
  constructor
  · exact (Category.assoc _ _ _).trans (congrArg (p ≫ ·) D.box_path)
  · rw [← D.recovery.left]
    exact congrArg (fun L => Line.reindex L (p ≫ Flat.inner N.code.innerCode)) D.restricts.left.symm

theorem at_based (v : X ⟶ N.marked.boxPaths.total) :
    (v ≫ D.along) ≫ D.laws.inv = v ≫ D.based.laws.inv ≫ N.code.outerCode.unit ∧
    D.laws.right.reindex (v ≫ D.along) =
      (((Recenter.recover_along (Flat.intro_over N.q N.marked.point) D.based.laws).line
        (D.recovery.ordinary.lift.atEnd true)).reindex v).post D.along := by
  constructor
  · exact (Category.assoc _ _ _).trans (congrArg (v ≫ ·) D.restricts.backward.symm)
  · rw [← D.recovery.right]
    exact congrArg (fun L => Line.reindex L v) D.restricts.right.symm

theorem at_refl (ζ : Env F ρ A finish) :
    let z := endpoint F ρ A ζ (boxed diagonal)
    ∃ (r : Flat.space F.family ⟶ (singleton (Flat.diag_over F.family)).total)
      (L : Line (Flat.space F.family) (singleton (Flat.diag_over F.family)).total),
      (singleton (Flat.diag_over F.family)).line r = Line.const (Flat.diag F.family) ∧
      (L.reindex z).atEnd false =
        PathCode.decoded D ρ A ζ (empty N X) (free.subst (keep.paste close)) ∧
      (L.reindex z).atEnd true = z ≫ r ∧
      L.reindex (Flat.box F.family) = D.branch.beta.post D.along := by
  intro z
  obtain ⟨r, _, k, _, L, _, s, t, u⟩ := D.beta N.center
  exact ⟨r, L, k, (congrArg (z ≫ ·) s).trans (Category.assoc _ _ _).symm,
    congrArg (z ≫ ·) t, u⟩

end Examples.SmoothOpenDecode
