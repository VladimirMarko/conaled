import SquareKit.Internal.Cubical.SmoothMapLaw
import SquareKit.Internal.Cubical.SmoothExchangeTerm

/-! Replace both crisp function variables by composites while
mapping a free ordinary input. Then erase the extra loops and
instantiate the ordinary input at a weakened box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothMapTerm
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  Flat.Source Flat.Source.Mapped

inductive Node where
  | a | b | c
inductive Arrow : Node → Node → Type where
  | f : Arrow .a .b
  | g : Arrow .b .c
  | h : Arrow .a .a
  | k : Arrow .c .c
instance : Quiver Node := ⟨Arrow⟩

abbrev A := (Paths.of Node).obj .a
abbrev B := (Paths.of Node).obj .b
abbrev C := (Paths.of Node).obj .c
abbrev f : A ⟶ B := (Paths.of Node).map Arrow.f
abbrev g : B ⟶ C := (Paths.of Node).map Arrow.g
abbrev h : A ⟶ A := (Paths.of Node).map Arrow.h
abbrev k : C ⟶ C := (Paths.of Node).map Arrow.k

def expand : Node ⥤q Paths Node where
  obj := (Paths.of Node).obj
  map := fun {_ _} e => match e with
    | Arrow.f => h ≫ f
    | Arrow.g => g ≫ k
    | Arrow.h => h
    | Arrow.k => k

def shrink : Node ⥤q Paths Node where
  obj := (Paths.of Node).obj
  map := fun {_ _} e => match e with
    | Arrow.f => f
    | Arrow.g => g
    | Arrow.h => 𝟙 A
    | Arrow.k => 𝟙 C

inductive Slot : Paths Node → Zone → Ty → Type where
  | x : Slot A .ordinary .flat
  | y : Slot A .crisp .atom

abbrev x : Term Slot A .ordinary .flat := .var Slot.x
abbrev y : Term Slot A .crisp .atom := .var Slot.y

def first : Assignment Slot Slot (Paths.lift expand)
  | _, _, _, .x => x.map h
  | _, _, _, .y => y

def second : Assignment Slot Slot (Paths.lift shrink)
  | _, _, _, .x => y.box.weaken
  | _, _, _, .y => y

theorem images :
    (x.map (f ≫ g)).subst first = (x.map h).map ((h ≫ f) ≫ (g ≫ k)) ∧
    (x.subst first).subst second = y.box.weaken.map (𝟙 A) := by
  constructor
  · change (x.map h).map ((Paths.lift expand).map (f ≫ g)) = _
    rw [Functor.map_comp]
    exact congrArg (Term.map · (x.map h)) (congrArg₂ (· ≫ ·)
      (Paths.lift_toPath expand Arrow.f) (Paths.lift_toPath expand Arrow.g))
  · exact congrArg (Term.map · y.box.weaken) (Paths.lift_toPath shrink Arrow.h)

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u}} {X : Ordinary.{u}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} (D : Node ⥤q Over (δ K))
    (P : ∀ j, LocalOperations ((Paths.lift D).obj j).hom)
    (γ : Valuation Slot (Paths.lift D) σ ρ)

theorem joint :
    let F := Paths.lift expand
    let M := Paths.lift D
    let Q := fun j => P (F.obj j)
    let η := act first M P γ
    ((x.map f).subst first).eval M P γ = (x.map f).eval (F ⋙ M) Q η ∧
    (x.subst first).composition M P γ (F.map f) (F.map g) =
      x.composition (F ⋙ M) Q η f g ∧
    (x.subst first).naturality M P γ (F.map f) = x.naturality (F ⋙ M) Q η f :=
  ⟨Term.eval_subst first _ P γ _, Term.laws_subst f g first _ P γ x⟩

theorem paste_law :
    let F := Paths.lift expand
    let G := Paths.lift shrink
    let M := Paths.lift D
    ((x.subst first).subst second).naturality M P γ (G.map (F.map f)) =
      (x.subst (paste first second)).naturality M P γ ((F ⋙ G).map f) :=
  congrArg (fun t => Term.naturality (Paths.lift D) P γ
    ((Paths.lift shrink).map ((Paths.lift expand).map f)) t) (x.comp first second)

theorem boxed :
    let M := Paths.lift D
    (y.box.map f).eval M P γ = (y.apply f).box.eval M P γ ∧
    y.box.composition M P γ f g = Line.const (((y.apply f).apply g).box.eval M P γ).val ∧
    y.box.naturality M P γ f = Line.const ((y.apply f).eval M P γ).val :=
  ⟨y.map_box _ P γ f, y.composition_box _ P γ f g, y.naturality_box _ P γ f⟩

theorem identity_law :
    x.subst (Mapped.identity Slot) = x ∧
    (x.map (𝟙 A)).eval (Paths.lift D) P γ = x.eval (Paths.lift D) P γ := by
  refine ⟨x.unit, Subtype.ext ?_⟩
  simp only [Term.eval, Mapped.map_id]
  rfl

theorem old (m : Expr (Slot A) .ordinary .flat) :
    (embed Slot A m).eval (Paths.lift D) P γ = m.eval (P A) (γ A) :=
  eval_embed _ P γ m

theorem old_subst (r : ∀ j, Sub (Slot j) (Slot j)) (t : Expr (Slot A) .ordinary .flat) :
    (embed Slot A t).subst (F := 𝟭 (Paths Node)) (Δ := Slot)
      (fun {j _ _} v => embed Slot j (r j v)) = embed Slot A (t.subst (r A)) :=
  embed_subst (F := 𝟭 (Paths Node)) r t

theorem endpoints :
    let M := Paths.lift D
    let t := x.subst first
    let i := (Paths.lift expand).map f
    let H := t.naturality M P γ i
    H.Above (D.obj .b).hom (Line.const (ρ ≫ delta σ)) ∧
    H.atEnd false = ((t.map i).counit.eval M P γ).val ∧
    H.atEnd true = ((t.counit.apply i).eval M P γ).val :=
  (x.subst first).naturality_ends _ P γ _

theorem erased :
    let M := Paths.lift D
    let F := Paths.lift expand ⋙ Paths.lift shrink
    (x.subst (paste first second)).naturality M P γ (F.map f) =
      Line.const (ρ ≫ ((y.apply f).eval M P γ).val) := by
  intro M F
  have i : F.map f = f := by
    change (Paths.lift shrink).map ((Paths.lift expand).map f) = f
    have a₀ : (Paths.lift expand).map f = h ≫ f := Paths.lift_toPath expand Arrow.f
    have b₀ : (Paths.lift shrink).map f = f := Paths.lift_toPath shrink Arrow.f
    have c₀ : (Paths.lift shrink).map h = 𝟙 A := Paths.lift_toPath shrink Arrow.h
    erw [a₀, (Paths.lift shrink).map_comp h f, c₀, b₀, Category.id_comp]
  rw [i, ← x.comp first second, images.2]
  refine Eq.trans ?_ (congrArg (Line.reindex · ρ) (y.naturality_box M P γ f))
  simp only [Term.naturality, Term.eval]
  erw [Mapped.map_id]
  rfl

theorem restrict {H : SquareKit.Cubical.Presheaf.Context.{u}} {Y : Ordinary.{u}}
    {π : Y ⟶ δ H} (l : H ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta l) :
    let M := Paths.lift D
    let η := precompose M γ l m e
    ((x.map h).eval M P η).val = m ≫ ((x.map h).eval M P γ).val ∧
    (x.map h).naturality M P η f = ((x.map h).naturality M P γ f).reindex m ∧
    (y.apply f).box.naturality M P η g = ((y.apply f).box.naturality M P γ g).reindex (delta l) :=
  ⟨(x.map h).eval_pre _ P γ l m e, (x.map h).naturality_pre _ P γ f l m e,
    (y.apply f).box.naturality_pre _ P γ g l m e⟩

section
variable {U V : SquareKit.Cubical.Presheaf.Context.{3}} {Y : Ordinary.{3}}
    {l : V ⟶ U} {π : Y ⟶ δ V} (W : Node ⥤q Over (δ U))
    (Q : ∀ j, LocalOperations ((Paths.lift W).obj j).hom)
    (η : Valuation Slot (Paths.lift W) l π)

theorem levels (a₀ : SmallFibers.{3,0} (W.obj .a).hom)
    (b₀ : SmallFibers.{3,2} (W.obj .b).hom) (c₀ : SmallFibers.{3,1} (W.obj .c).hom) :
    let M := Paths.lift W
    let t := x.subst first
    let i := (Paths.lift expand).map f
    let j := (Paths.lift expand).map g
    let H := t.composition M Q η i j
    SmallFibers.{3,0} (Flat.display (W.obj .a).hom) ∧
    SmallFibers.{3,2} (Flat.display (W.obj .b).hom) ∧
    SmallFibers.{3,1} (Flat.display (W.obj .c).hom) ∧
    H.Above (Flat.display (W.obj .c).hom) (Line.const (π ≫ delta l)) ∧
    H.atEnd false = ((t.map (i ≫ j)).eval M Q η).val ∧
    H.atEnd true = (((t.map i).map j).eval M Q η).val :=
  ⟨Flat.small a₀, Flat.small b₀, Flat.small c₀, Term.composition_ends _ Q η _ _ _⟩
end

end Examples.SmoothMapTerm
