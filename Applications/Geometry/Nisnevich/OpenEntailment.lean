import Applications.Geometry.Nisnevich.InverseImage
import SquareKit.Internal.EntailmentChange
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Monad.Limits

/-! Nested opens as classified propositions on the smooth Nisnevich site. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits SquareKit SquareKit.Internal SheafPredicate
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich.OpenEntailment
universe u

abbrev Sh (S : Scheme.{u}) := Sheaf (topology S) (Type (u+1))
variable {S T R : Scheme.{u}} {V W : S.Opens}

def proposition (V : S.Opens) : MonoOver (⊤_ (Sh S)) :=
  MonoOver.mk (inclusion _ (overOpen_closed (⊤_ (Sh S)) V))

def nested (h : V ≤ W) : Entailment.Model (Sh S) :=
  Arrow.mk (show proposition V ⟶ proposition W from MonoOver.homMk
    (lift _ (overOpen_closed _ W) (inclusion _ (overOpen_closed _ V))
      (fun _ x t => h (x.property t))) (terminal.hom_ext _ _))

lemma pre (b : T ⟶ S) (h : V ≤ W) : b ⁻¹ᵁ V ≤ b ⁻¹ᵁ W := fun _ hx => h hx

private lemma same_subtype {A : Sh T} {P Q : Subfunctor A.obj} {p : Closed P} {q : Closed Q}
    (h : P = Q) : subtype P p = subtype Q q := by subst Q; rfl

variable [CompactSpace S] [QuasiSeparatedSpace S]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (b : T ⟶ S) [Smooth b] [QuasiCompact b] [QuasiSeparated b]

abbrev change := geometric.{u,u+1} b

/-- Identify the transported range, then normalize the terminal object. -/
def pulled (V : S.Opens) :
    (SubterminalChange.pull (change b)).obj (proposition V) ≅ proposition (b ⁻¹ᵁ V) := by
  let A := ⊤_ (Sh S)
  let F := (change b).inverseImage
  let m := F.map (inclusion _ (overOpen_closed A V))
  let e := SheafTruncation.rangeIso m (injective_app m)
  let p := overOpen_closed (F.obj A) (b ⁻¹ᵁ V)
  have t : Subfunctor.range m.hom = overOpen (F.obj A) (b ⁻¹ᵁ V) :=
    transport_overOpen b A V
  let r : F.obj (subtype _ (overOpen_closed A V)) ≅ subtype _ p :=
    e ≪≫ eqToIso (same_subtype t)
  let s := asIso (terminalComparison F)
  let q := overOpen_closed (⊤_ (Sh T)) (b ⁻¹ᵁ V)
  let f := lift _ q (inclusion _ p ≫ s.hom) (fun _ x => x.property)
  let g := lift _ p (inclusion _ q ≫ s.inv) (fun _ x => x.property)
  refine MonoOver.isoMk (r ≪≫ ⟨f, g, ?_, ?_⟩) (terminal.hom_ext _ _)
  · apply (cancel_mono (inclusion _ p)).mp
    apply (cancel_mono s.hom).mp
    exact terminal.hom_ext _ _
  · apply (cancel_mono (inclusion _ q)).mp
    exact terminal.hom_ext _ _

def pulledModel (h : V ≤ W) :
    (Entailment.pull (change b)).obj (nested h) ≅ nested (pre b h) :=
  Arrow.isoMk (pulled b V) (pulled b W) (Subsingleton.elim _ _)

variable {B : Type*} [Category B] [HasInitial B] [HasFiniteLimits B]
  [HasStrictInitialObjects B] (a : GeometricMorphism (Sh S) B)

abbrev classify (h : V ≤ W) :=
  (Entailment.classifier (topology S) a).inverse.obj (nested h)

/-- Classify then change source, or take the two preimages then classify. -/
def compare (h : V ≤ W) :
    (classify a h).precomp (change b) ≅ classify ((change b).comp a) (pre b h) := by
  let E := Entailment.classifier (topology S) a
  let D := Entailment.classifier (topology T) ((change b).comp a)
  exact D.unitIso.app _ ≪≫ D.inverse.mapIso
    ((Entailment.sourceComparison a (change b)).app (classify a h) ≪≫
      (Entailment.pull (change b)).mapIso (E.counitIso.app (nested h)) ≪≫ pulledModel b h)

/-- Compare two inverse images on the actual carriers of the two propositions. -/
def components {f g : GeometricMorphism (Sh T) (Sh S)}
    (e : f.inverseImage ≅ g.inverseImage) (M : Entailment.Model (Sh S)) :
    (Entailment.pull f).obj M ≅ (Entailment.pull g).obj M :=
  Arrow.isoMk (MonoOver.isoMk (e.app M.left.obj.left) (terminal.hom_ext _ _))
    (MonoOver.isoMk (e.app M.right.obj.left) (terminal.hom_ext _ _)) (Subsingleton.elim _ _)

theorem identity (h : V ≤ W) :
    (pulledModel (𝟙 S) h).hom =
      (components (f := change (𝟙 S)) (g := .identity (Sh S))
        (inverseImageId _) (nested h)).hom ≫
        Entailment.pullId.hom.app (nested h) :=
  Subsingleton.elim _ _

variable [CompactSpace R] [QuasiSeparatedSpace R]
  (c : R ⟶ T) [Smooth c] [QuasiCompact c] [QuasiSeparated c]

theorem successive (h : V ≤ W) :
    (Entailment.pull (change c)).map (pulledModel b h).hom ≫
      (pulledModel c (pre b h)).hom =
    (Entailment.pullComp (change b) (change c)).hom.app (nested h) ≫
      (components (f := (change c).comp (change b)) (g := change (c ≫ b))
        (inverseImageComp b c _) (nested h)).hom ≫
      (pulledModel (c ≫ b) h).hom :=
  Subsingleton.elim _ _

local instance (X : Scheme.{u}) : HasInitial (Sh X) :=
  hasColimitsOfShape_of_reflective (sheafToPresheaf (topology X) (Type (u+1)))

abbrev original (h : V ≤ W) := classify (GeometricMorphism.identity (Sh S)) h

abbrev changed (h : V ≤ W) :=
  classify ((change b).comp (GeometricMorphism.identity (Sh S))) (pre b h)

def overBase (h : V ≤ W) : (original h).precomp (change b) ≅ changed b h :=
  compare b (GeometricMorphism.identity (Sh S)) h

/-- Keep the two substitutions visible on the base leg and the lifted morphism. -/
def twice (h : V ≤ W) :
    ((classify a h).precomp (change b)).precomp (change c) ≅
      classify ((change c).comp ((change b).comp a)) (pre c (pre b h)) :=
  (GeometricMorphism.Lift.precompFunctor (change c)).mapIso (compare b a h) ≪≫
    compare c ((change b).comp a) (pre b h)

def twiceOverBase (h : V ≤ W) :=
  twice b (GeometricMorphism.identity (Sh S)) c h

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich.OpenEntailment
