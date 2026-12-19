import SquareKit.Internal.Cubical.SmoothCongAction
import SquareKit.Internal.Cubical.SmoothSectionCurry

/-! Specialize a fixed function induction with the fibers already
used by the caller. Keep both coordinates of their classifying maps. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.AtFunction
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (Y : Fiber Z h)

variable {k Y} {X : Fiber Z (composite k h)}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    {C : Fiber.Change k X Y} {R : Fiber.Change k' X' Y'}
    {a : A ⟶ A'} {b : B ⟶ B'} {H : Naturality Y Y' b}
    (W : AtFunction C R a H)

def Parameters : Prop :=
  W.branch.term.parameter = σ ≫ H.run.branch.term.parameter ∧
  W.branch.term.firstMap = m.app here ≫ H.run.branch.term.firstMap ∧
  W.branch.term.pathMap = C.pathIndex ≫ H.run.branch.term.pathMap

theorem parameters : W.Parameters :=
  ⟨W.branch.parameter, W.branch.first, W.branch.path⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.AtFunction

namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter FunctionGraph
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (Z : Leaf D) {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    (h : IsPullback f p F.family (delta s)) (k : IsPullback g q F.family (delta t))

variable {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((FunctionGraph.functions p q).obj here)}
    {b : Y ⟶ δ ((FunctionGraph.functions p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    (l : IsPullback i r p (delta (crispBase p q))) (m : IsPullback j b q (delta (crispBase p q)))


variable {Z h k l m}

/-- Change the presentation along equal name and total maps. Keep the
displays and comparison definitionally available to their clients. -/
def Fiber.present (P : Fiber Z h) {s' : K ⟶ F.codes} {f' : A ⟶ F.total}
    (h' : IsPullback f' p F.family (delta s')) (_ : s' = s) (e : f' = f) : Fiber Z h' where
  B := P.B
  C := P.C
  q := P.q
  l := P.l
  x := P.x
  first := P.first
  center := P.center
  t := P.t
  j := P.j
  ends := P.ends
  M := P.M
  i := P.i
  u := P.u
  left := by rw [e]; exact P.left
  lift := by rw [e]; exact P.lift
  point := by rw [e]; exact P.point
  right := P.right
  second := P.second
  atEnd := P.atEnd
  rest := by rw [e]; exact P.rest
  diag := by rw [e]; exact P.diag
  U := P.U
  path := P.path
  laws := P.laws
  refl := by rw [e]; exact P.refl
  H := P.H
  above := P.above
  start := P.start
  finish := P.finish
  compute := by rw [e]; exact P.compute

namespace FunctionInput
variable (G : FunctionInput Z h k l m) (P : Fiber Z h) (Q : Fiber Z k) {c : A ⟶ B}

theorem name_eq {z : δ K ⟶ FunctionGraph.functions p q}
    (e : z ≫ FunctionGraph.base p q = delta (𝟙 K)) (s : K ⟶ F.codes) :
    z.app here ≫ crispBase p q ≫ s = s :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (NatTrans.congr_app e here)).trans
    (Category.id_comp _))

structure Argument (l : IsPullback i r p (delta (crispBase p q)))
    (m : IsPullback j b q (delta (crispBase p q))) (c : A ⟶ B) where
  name : δ K ⟶ FunctionGraph.functions p q
  over : name ≫ FunctionGraph.base p q = delta (𝟙 K)
  evaluates : SectionSpace.atSquare (SectionSpace.variableSquare p) (i := p) (q := q) name over = c
  x : A ⟶ X
  y : B ⟶ Y
  left : IsPullback x p r (delta (name.app here))
  right : IsPullback y q b (delta (name.app here))
  fst : x ≫ i = 𝟙 _
  snd : y ≫ j = 𝟙 _
  commutes : c ≫ y = x ≫ FunctionGraph.generic l m

variable (a : Argument l m c)

abbrev Argument.fromLeft := P.present (composite a.left (composite l h))
  (name_eq a.over s) (by rw [← Category.assoc, a.fst, Category.id_comp])

abbrev Argument.fromRight := Q.present (composite a.right (composite m k))
  (name_eq a.over t) (by rw [← Category.assoc, a.snd, Category.id_comp])

structure Application (c : A ⟶ B) where
  argument : Argument l m c
  source : Fiber.Change argument.left (argument.fromLeft P) G.left
  target : Fiber.Change argument.right (argument.fromRight Q) G.right
  result : Fiber.AtFunction source target c G.proof

theorem argument (l : IsPullback i r p (delta (crispBase p q)))
    (m : IsPullback j b q (delta (crispBase p q))) (o : c ≫ q = p) :
    Nonempty (Argument l m c) := by
  obtain ⟨z, e, w⟩ := SectionSpace.atSquare_exists (SectionSpace.variableSquare p)
    (i := p) (q := q) c (o.trans (Category.comp_id _).symm)
  obtain ⟨x, y, u, v, a, d, j₀⟩ := generic_square l m (σ := 𝟙 K) (z := z)
    (α := 𝟙 A) (β := 𝟙 B) (c := c) (a := p) (d := q) e
    (SectionSpace.variableSquare p).flip (SectionSpace.variableSquare q).flip o
    ((Category.comp_id _).trans w.symm)
  exact ⟨⟨z, e, w, x, y, u, v, a, d, j₀⟩⟩

theorem apply_map (o : c ≫ q = p) : Nonempty (G.Application P Q c) := by
  obtain ⟨d⟩ := argument l m o
  obtain ⟨S⟩ := Fiber.change d.left (d.fromLeft P) G.left
  obtain ⟨T⟩ := Fiber.change d.right (d.fromRight Q) G.right
  obtain ⟨R⟩ := G.proof.at_function S T o d.commutes
  exact ⟨⟨d, S, T, R⟩⟩

namespace Application
variable {G P Q} (U : G.Application P Q c)

abbrev line : Line (space (proj P.t P.ends)) (paths (Flat.display Q.t) (introEnds Q.t Q.ends)) :=
  U.result.line

theorem endpoints (S : Fiber.Map P Q c) :
    U.line.atEnd false = P.U.decode ≫ S.decoded ∧
    U.line.atEnd true = S.boxed ≫ Q.U.decode := by
  let V : Fiber.Map P Q c :=
    ⟨S.over, U.result.i, U.result.j, U.result.first, U.result.left, U.result.y, U.result.right, U.result.x⟩
  rw [Subsingleton.elim S V]
  exact ⟨U.result.start, U.result.finish⟩

abbrev input := onSource U.source.right U.source.ends P.M.over G.left.M.over
abbrev output := onTarget U.target.right U.target.ends

theorem restrict : U.line.post U.output = G.proof.run.line.reindex U.input :=
  U.result.restrict

theorem square :
    U.result.datum.square.post U.output =
      G.proof.datum.square.reindex (cylinderMap (delta (U.argument.x.app here))) :=
  U.result.square

end Application
end FunctionInput
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
