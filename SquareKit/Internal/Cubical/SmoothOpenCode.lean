import SquareKit.Internal.Cubical.SmoothCompositionalFlat
import SquareKit.Internal.Cubical.SmoothCodeArguments

/-! Interpret open Code by a single pair of named matches on the
generic family. The first leaf keeps its second argument ordinary. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open Flat.Source (Zone)
universe v
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source
universe u
variable {α β : Type v} {V W : Names.{v}} {i : Zone} {a : Ty α}
    {σ : Sub α β V W} {Γ : Context α V} {Δ : Context β W} {x : Raw α V i}
open Mixed Flat
variable (F : FlatCodes.{u+1})
structure PathCode where
  small : SmallFibers.{u+1,u} F.family
  B : Ordinary.{u+1}
  C : Ordinary.{u+1}
  q : B ⟶ δ (F.total.obj here)
  l : B ⟶ F.total
  x : δ (F.total.obj here) ⟶ B
  h : IsPullback l q F.family (delta (F.family.app here))
  center : x ≫ l = Flat.eval F.total
  t : C ⟶ δ (B.obj here)
  j : C ⟶ B
  ends : Bool → (δ (B.obj here) ⟶ C)
  marked : Marked q x t j ends
  code : NamedCode h (Types.flatten (Types.path h marked F.operations small))

abbrev PathCode.branch {F : FlatCodes.{u+1}} (N : PathCode F) :=
  Types.flatten (Types.path N.h N.marked F.operations N.small)

variable {X : Ordinary.{u+1}} {K : Presheaf.Context.{u+1}} (ρ : X ⟶ δ K)
    (D : α → (K ⟶ F.codes)) (E : β → (K ⟶ F.codes))
    (η : Env F ρ E Δ) (h : σ.Typed Γ Δ) (N : PathCode F)

variable {y z : Raw α V .ordinary}
    (m : HasType Γ y a.flat) (n : HasType Γ z a.flat)

theorem code_subst :
    pair F ρ E η (m.subst h) (n.subst h) ≫ N.code.outerCode.code =
      pair F ρ (fun x => (σ.types x).eval F E) (Sub.act F ρ E η h) m n ≫ N.code.outerCode.code :=
  congrArg (· ≫ N.code.outerCode.code) (pair_subst F ρ E η h m n)

variable (γ : Env F ρ D Γ) {r s : Raw α V .crisp}
    (p : HasType Γ r a) (q : HasType Γ s a)

abbrev boxed := HasType.weaken (HasType.box p)

theorem endpoint_box :
    endpoint F ρ D γ (boxed p) = ρ ≫ introMap F.family (p.eval F ρ D γ).val := by
  apply F.square.hom_ext
  · refine (FlatCodes.Value.read_map _).trans ?_
    exact (Category.assoc _ _ _).symm
  · refine (endpoint_over _ _ _ _ _).trans ?_
    have w : (p.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (p.eval F ρ D γ).property
    exact ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (Source.box_over _ w))).symm

theorem code_first :
    ∃ w : X ⟶ space N.q,
      w ≫ display N.q = ρ ≫ raw.map (p.eval F ρ D γ).val ∧
      w ≫ Flat.change N.h = endpoint F ρ D γ n ∧
      pair F ρ D γ (boxed p) n ≫ N.code.outerCode.code = w ≫ N.code.innerCode.code := by
  have o : (p.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (p.eval F ρ D γ).property
  obtain ⟨w, b, c, l, r, t⟩ := N.code.first_box o (endpoint F ρ D γ n) (m₀ := ρ) (endpoint_over F ρ D γ n)
  refine ⟨w, b, c, ?_⟩
  refine Eq.trans (congrArg (· ≫ N.code.outerCode.code) ?_) t
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, endpoint_box]
    exact l.symm
  · erw [pair, pullback.lift_snd]
    exact r.symm

theorem code_both :
    ∃ z : δ K ⟶ N.B, z ≫ N.q = raw.map (p.eval F ρ D γ).val ∧
      z ≫ N.l = (q.eval F ρ D γ).val ∧
      pair F ρ D γ (boxed p) (boxed q) ≫ N.code.outerCode.code =
        ρ ≫ raw.map z ≫ N.branch.code := by
  have o : (p.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (p.eval F ρ D γ).property
  have u : (q.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (q.eval F ρ D γ).property
  obtain ⟨z, b, c, l, r, t⟩ := N.code.at_boxes o u
  refine ⟨z, b, c, ?_⟩
  erw [← t, ← Category.assoc]
  apply congrArg (· ≫ N.code.outerCode.code)
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, endpoint_box, Category.assoc ρ, l]
  · erw [pair, pullback.lift_snd, endpoint_box, Category.assoc ρ, r]

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
