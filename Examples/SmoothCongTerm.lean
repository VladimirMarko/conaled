import Examples.SmoothMapTerm
import SquareKit.Internal.Cubical.SmoothCongSubstitution

/-! Move both endpoints by an endomorphism and apply a word beginning
with that endomorphism. Only afterwards supply a box and identify the points. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongTerm
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  Flat.Source Flat.Source.Mapped Cong SmoothMapTerm

inductive Point : Paths Node → Zone → Ty → Type where
  | atEnd : Bool → Point A .crisp .atom

inductive Input : Slots (Paths Node) where
  | path : Input A .crisp
  | free : Input A .ordinary

abbrev point (j : Bool) : Term Point A .crisp .atom := .var (.atEnd j)
abbrev path : Arg Point Input A .crisp := .var .path
abbrev free : Arg Point Input A .ordinary := .var .free

def ends : Ends Point Input where
  point x := by cases x <;> exact point

def movePoints : Assignment Point Point (Paths.lift expand)
  | _, _, _, .atEnd j => (point j).apply h

def keep : Assignment Point Point (Paths.lift shrink)
  | _, _, _, .atEnd j => point j

def identify : Assignment Point Point (𝟭 (Paths Node))
  | _, _, _, .atEnd _ => point false

def move : Cong.Sub ends ends movePoints where
  image x := by cases x; exact path.map h; exact free.map h
  typed x j := by cases x <;> rfl

def supply : Cong.Sub ends ends keep where
  image x := by cases x; exact path; exact path.box
  typed x j := by cases x <;> rfl

def diagonal : Cong.Sub ends ends identify where
  image x := by cases x; exact .refl (point false); exact (Arg.refl (point false)).box
  typed x j := by cases x <;> rfl

theorem reject_diagonal (a : Cong.Sub ends ends (Mapped.identity Point)) :
    a.image Input.free ≠ (Arg.refl (point false)).box := by
  intro h
  have e := a.typed Input.free true
  rw [h, Term.unit] at e
  change point false = point true at e
  cases e

theorem twice (j : Bool) :
    ((free.map f).subst move).endAt ends j = ((point j).apply h).apply (h ≫ f) := by
  change ((point j).apply h).apply ((Paths.lift expand).map f) = _
  exact congrArg (Term.apply · ((point j).apply h)) (Paths.lift_toPath expand Arrow.f)

theorem paste :
    ((free.subst move).subst supply).subst diagonal =
      free.subst ((move.paste supply).paste diagonal) ∧
    (free.subst supply).subst diagonal = (Arg.refl (point false)).box ∧
    path.subst (Cong.Sub.identity ends) = path := by
  rw [Arg.paste move supply, Arg.paste, Arg.unit]
  exact ⟨rfl, rfl, rfl⟩

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} {T : Crisp.FlatCodes.{u+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Crisp.Syntax.PathCode.Leaf H}
    {M : Paths Node ⥤ Over (δ K)} (G : Diagram Z M) (γ : Valuation Point M σ ρ)
    (w : Inputs Input G ρ) (o : Valid G γ w ends)

theorem named (Z : Crisp.Syntax.PathCode.Leaf H) (M : Paths Node ⥤ Over (δ K))
    (s : Paths Node → (K ⟶ T.codes)) (a : ∀ A, (M.obj A).left ⟶ T.total)
    (b : ∀ A, IsPullback (a A) (M.obj A).hom T.family (delta (s A))) :
    ∃ G : Diagram Z M, G.name = s ∧ G.label = a :=
  ⟨Diagram.ofNames Z M s a b, rfl, rfl⟩

theorem endpoints {z : L ⟶ (G.fiber A).B.obj here}
    (x : z ≫ (G.fiber A).q.app here = G.point γ (point false))
    (y : z ≫ (G.fiber A).l.app here = G.point γ (point true)) :
    z = G.pair γ point := G.pair_unique γ point x y

include o in
theorem joint :
    let R := G.pre (Paths.lift expand)
    let η := act movePoints M G.ops γ
    let v := move.act G γ w
    Valid R η v ends ∧
    ((free.map f).subst move).eval G γ w = (free.map f).eval R η v ∧
    ((free.map f).subst move).eval G γ w ≫ G.base B .ordinary =
      ρ ≫ delta (G.pair γ (fun j => ((point j).apply h).apply (h ≫ f))) := by
  refine ⟨move.valid G γ w o, Arg.eval_subst move G γ w _, ?_⟩
  have t := ((free.map f).subst move).typed G γ w ends o
  rw [funext twice] at t
  exact t

theorem applied :
    (((free.map f).subst move).subst supply).eval G γ w =
      (free.map f).eval (G.pre (Paths.lift expand ⋙ Paths.lift shrink))
        (act (Mapped.paste movePoints keep) M G.ops γ) ((move.paste supply).act G γ w) := by
  rw [Arg.paste]
  exact Arg.eval_subst (move.paste supply) G γ w _

theorem on_box :
    (path.box.map f).eval G γ w = (path.map f).box.eval G γ w ∧
    ((free.map f).subst move).endAt ends false = ((point false).apply f).subst movePoints :=
  ⟨path.box_map G γ w f, Arg.endAt_subst move (free.map f) false⟩

include o in
theorem restrict {U : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    {π : Y ⟶ δ U} (l : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta l) :
    let η := precompose M γ l m e
    let v := w.pre G π l m
    Valid G η v ends ∧ (free.map h).eval G η v = m ≫ (free.map h).eval G γ w ∧
    (path.map h).eval G η v = delta l ≫ (path.map h).eval G γ w :=
  ⟨Valid.pre G γ w l m e o, Arg.eval_pre G γ w l m e _, Arg.eval_pre G γ w l m e _⟩

end Examples.SmoothCongTerm
