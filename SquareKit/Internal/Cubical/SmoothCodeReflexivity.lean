import SquareKit.Internal.Cubical.SmoothOpenCode
import SquareKit.Internal.Cubical.SmoothOrdinaryCode

/-! Read code-refl at an ordinary argument. On a box its map to the
total space of the universe recovers the specified boxed reflexivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source Mixed Vertical
universe u v
variable {α : Type v} {V : Names.{v}} {Γ : Context α V} {a : Ty α}
    {F : FlatCodes.{u+1}} {X : Ordinary.{u+1}} {K : Presheaf.Context.{u+1}}
    (N : PathCode F)
structure Reflexivity where
  sectionMap : Flat.space F.family ⟶ N.code.outerCode.space
  over : sectionMap ≫ N.code.outerCode.display = Flat.diag F.family
  computes : (Flat.box F.family ≫ sectionMap) ≫ N.code.outerCode.front =
    (Flat.raw.map N.marked.reflPath ≫ Flat.box (proj N.t N.ends)) ≫
      (codeBranch F.operations N.small N.h N.marked).map

variable {N} (R : Reflexivity N)
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (γ : Env F ρ D Γ)
    {y : Raw α V .ordinary} (m : HasType Γ y a.flat)

def Reflexivity.term := endpoint F ρ D γ m ≫ R.sectionMap

theorem Reflexivity.term_over :
    R.term ρ D γ m ≫ N.code.outerCode.display = pair F ρ D γ m m := by
  rw [term, Category.assoc, R.over]
  apply pullback.hom_ext
  · erw [Category.assoc, Flat.diag, pullback.lift_fst, Category.comp_id, pair, pullback.lift_fst]
  · erw [Category.assoc, Flat.diag, pullback.lift_snd, Category.comp_id, pair, pullback.lift_snd]

theorem Reflexivity.named :
    (R.term ρ D γ m ≫ N.code.outerCode.front) ≫ Decoding.localMap =
      pair F ρ D γ m m ≫ N.code.outerCode.code := by
  erw [Category.assoc, N.code.outerCode.decoded.w, ← Category.assoc, R.term_over]
  rfl

abbrev PathCode.reflName (N : PathCode F) :=
  (Flat.raw.map N.marked.reflPath ≫ Flat.box (proj N.t N.ends)) ≫
    (codeBranch F.operations N.small N.h N.marked).map

theorem Reflexivity.at_box {r : Raw α V .crisp} (p : HasType Γ r a) :
    R.term ρ D γ (boxed p) ≫ N.code.outerCode.front =
      ρ ≫ delta ((p.eval F ρ D γ).val.app here) ≫ N.reflName := by
  erw [term, endpoint_box, Flat.introMap, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (Flat.box F.family), R.computes]
  rfl

theorem Reflexivity.term_conv {z : Raw α V .ordinary}
    (n : HasType Γ z a.flat) (c : Conv m n) :
    R.term ρ D γ m = R.term ρ D γ n :=
  congrArg (· ≫ R.sectionMap) (endpoint_conv F ρ D γ m n c)

theorem Reflexivity.term_subst {β : Type v} {W : Names.{v}} {Δ : Context β W}
    {σ : Sub α β V W} (E : β → (K ⟶ F.codes)) (η : Env F ρ E Δ) (h : σ.Typed Γ Δ) :
    R.term ρ E η (m.subst h) =
      R.term ρ (fun x => (σ.types x).eval F E) (Sub.act F ρ E η h) m :=
  congrArg (· ≫ R.sectionMap) (endpoint_subst F ρ E η h m)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
