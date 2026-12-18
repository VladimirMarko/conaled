import Examples.SmoothFlatSource
import SquareKit.Internal.Cubical.SmoothFlatLaws

/-! Apply the Flat laws after changing the context and substituting a box. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFlatLaws
open CategoryTheory SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Flat.Source SmoothFlatSource
universe u
variable {K L M J : Context.{u+1}} {A B C X : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ L} {r : C ⟶ δ M} {σ : J ⟶ K} {ρ : X ⟶ δ J}
    {s : K ⟶ L} {t : L ⟶ M} {x : A ⟶ B} {y : B ⟶ C}
    (h : x ≫ q = p ≫ delta s) (k : y ≫ r = q ≫ delta t)
    (P : LocalOperations p) (Q : LocalOperations q) (γ : Env Vars p σ ρ)

theorem twice :
    ((arg.subst inner).mapValue h P γ).val ≫ Flat.onMap k =
      Flat.introMap r (((Expr.var Vars.x).eval P γ).val ≫ x ≫ y) := by
  erw [show arg.subst inner = Expr.box (.var Vars.x) from rfl, Expr.map_box,
    Flat.onMap_intro, Category.assoc]

theorem branch :
    arg.naturality h P (fun v => (inner v).eval P γ) Q =
      Line.const (((Expr.var Vars.x).eval P γ).val ≫ x) :=
  (arg.naturality_subst h P γ Q inner).symm.trans (Expr.naturality_box h P γ Q (.var Vars.x))

example := branch h P Q (environment p)
example := twice h k P (environment p)
example := Expr.map_counit P γ (.var Vars.free)

end Examples.SmoothFlatLaws
