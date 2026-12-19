import SquareKit.Internal.Cubical.SmoothPartialCode
import SquareKit.Internal.Cubical.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothUnivalence

/-! Decode the family obtained from partial application. Transport
the actual code-refl and compare with the inverse of the open decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.PartialCode
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Decoding Recenter CodeElim
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} (C : N.PartialCode)
    {α : Type v} {V : Names.{v}} {Γ : Context α V} {a : Ty α} {y : Raw α V .ordinary}
    {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    (m : HasType Γ y a.flat)

theorem arguments_square :
    IsPullback (arguments ρ D η m) (projection F ρ D a)
      (Flat.pairBase F.family) (endpoint F ρ D η m) := by
  apply IsPullback.of_right _ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (Flat.display F.family) (Flat.display F.family)).flip
  erw [pullback.lift_snd, endpoint_over]
  exact (reflected F ρ D a).flip

theorem diagonal :
    atTerm F ρ D η a m ≫ arguments ρ D η m = endpoint F ρ D η m ≫ Flat.diag F.family := by
  rw [atTerm_arguments]
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, Category.assoc, Flat.diag, pullback.lift_fst, Category.comp_id]
  · erw [pair, pullback.lift_snd, Category.assoc, Flat.diag, pullback.lift_snd, Category.comp_id]

theorem decoded :
    ∃ j, N.code.outerCode.name.Restricts (decodeName (C.family ρ D η m)) (arguments ρ D η m) j := by
  obtain ⟨j, e, w⟩ := Witness.factor (decodeName (C.family ρ D η m)).square
    N.code.outerCode.name.square (C.family_eq ρ D η m).symm
  exact ⟨j, e, (C.family_eq ρ D η m).symm, w⟩

variable {E : N.InductionAt} (A : N.Decoder E)
abbrev pointOver := atTerm_over F ρ D η a m
abbrev displayAt := pullback.snd localMap (C.family ρ D η m)
abbrev operations := (decoderOps.pull (decodeName (C.family ρ D η m)).square).comp

variable {j : pullback localMap (C.family ρ D η m) ⟶ N.code.outerCode.space}
    (e : N.code.outerCode.name.Restricts (decodeName (C.family ρ D η m)) (arguments ρ D η m) j)

def seed :=
  e.square.lift ((reflexivity A).term ρ D η m) (atTerm F ρ D η a m)
    (((reflexivity A).term_over ρ D η m).trans (atTerm_arguments ρ D η m m).symm)

theorem seed_over : C.seed ρ D η m A e ≫ C.displayAt ρ D η m = atTerm F ρ D η a m :=
  e.square.lift_snd _ _ _

theorem seed_map : C.seed ρ D η m A e ≫ j = (reflexivity A).term ρ D η m :=
  e.square.lift_fst _ _ _

abbrev transport := codeLift (pointOver ρ D η m) (C.operations ρ D η m) (C.seed_over ρ D η m A e)

theorem encode :
    ∃ i : (singleton (pointOver ρ D η m)).total ⟶ (singleton (Flat.diag_over F.family)).total,
      IsPullback i (singleton (pointOver ρ D η m)).display (Flat.pairPaths F.family) (arguments ρ D η m) ∧
      (singleton (Flat.diag_over F.family)).line i =
        ((singleton (pointOver ρ D η m)).line (𝟙 _)).post (arguments ρ D η m) ∧
      (C.transport ρ D η m A e).atEnd true ≫ j =
        i ≫ A.laws.inv := by
  have h := arguments_square ρ D η m
  have d := diagonal ρ D η m
  obtain ⟨i, p, l⟩ := singleton_change (pointOver ρ D η m) (Flat.diag_over F.family) h d
  refine ⟨i, p, l, ?_⟩
  have k := codeLift_change (pointOver ρ D η m) (Flat.diag_over F.family) h e.square
    N.code.outerCode.operations.lawful (C.seed_over ρ D η m A e) A.over (C.seed_map ρ D η m A e) p.w l
  refine (congrArg (fun G => (codeLift (pointOver ρ D η m) G
    (C.seed_over ρ D η m A e)).atEnd true ≫ j) e.recover.1.symm).trans ?_
  exact k.trans (congrArg (i ≫ ·) A.encode.symm)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.PartialCode
