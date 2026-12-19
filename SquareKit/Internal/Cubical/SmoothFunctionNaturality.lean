import SquareKit.Internal.Cubical.SmoothFunctionInput
import SquareKit.Internal.Cubical.SmoothFiberBranch

/-! Fix one naturality induction before supplying the crisp function.
Recover the ordinary line, composition and induction along the evaluation square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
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
    (C : Fiber.Change k X Y) (R : Fiber.Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : a ≫ p' = p) (hb : b ≫ q' = q) (z : a ≫ m' = m ≫ b)


structure Naturality (Y : Fiber Z h) (Y' : Fiber Z h') (b : B ⟶ B') where
  over : b ≫ q' = q
  w : Y.B ⟶ Y'.B
  u : Y.C ⟶ Y'.C
  v : u ≫ Y'.t = Y.t ≫ delta (w.app here)
  e : ∀ j, Y.ends j ≫ u = delta (w.app here) ≫ Y'.ends j
  first : w ≫ Y'.q = Y.q ≫ delta (b.app here)
  left : w ≫ Y'.l = Y.l ≫ b
  right : u ≫ Y'.j = Y.j ≫ w
  datum : PathComposite (Flat.target Y'.t Y'.ends) (delta (b.app here ≫ Y'.x.app here))
    (Y.H.post (mapBoxPath v e)) (Y'.H.reindex (delta (b.app here))).reverse
  run : AtType.Extended Y.inductionAt (Y.U.natural_along v e Y'.U)
    (targetOps Y'.M.over (((F.operations.pull h').pull Y'.first).pull Y'.M.square).lawful)
    (Vertical.small_fibers (Flat.small (SmallFibers.pull
      (SmallFibers.pull (SmallFibers.pull N.small h') Y'.first) Y'.M.square)))
    datum.path (Flat.box (proj Y.t Y.ends))

variable (H : Naturality Y Y' b)

structure AtFunction (C : Change k X Y) (R : Change k' X' Y') (a : A ⟶ A') (H : Naturality Y Y' b) where
  i : X.B ⟶ X'.B
  j : X.C ⟶ X'.C
  y : j ≫ X'.t = X.t ≫ delta (i.app here)
  x : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n
  first : i ≫ X'.q = X.q ≫ delta (a.app here)
  left : i ≫ X'.l = X.l ≫ a
  right : j ≫ X'.j = X.j ≫ i
  datum : PathComposite (Flat.target X'.t X'.ends) (delta (a.app here ≫ X'.x.app here))
    (X.H.post (mapBoxPath y x)) (X'.H.reindex (delta (a.app here))).reverse
  square : datum.square.post (onTarget R.right R.ends) =
    H.datum.square.reindex (cylinderMap (delta (m.app here)))
  path : datum.path.post (onTarget R.right R.ends) = H.datum.path.reindex (delta (m.app here))
  line : Line (space (proj X.t X.ends)) (paths (Flat.display X'.t) (introEnds X'.t X'.ends))
  above : line.Above (Flat.target X'.t X'.ends) (Line.const (source X.t X.ends ≫ delta (i.app here)))
  start : line.atEnd false = X.U.decode ≫ mapBoxPath y x
  finish : line.atEnd true = mapPathBox y x ≫ X'.U.decode
  restrict : line.post (onTarget R.right R.ends) = H.run.line.reindex (onSource C.right C.ends X.M.over Y.M.over)
  branch : C.Branch R H.v H.e H.datum y x datum H.run line

include ha z in
theorem Naturality.at_function : Nonempty (AtFunction C R a H) := by
  obtain ⟨i, j, y, x, a₀, p₀, p₁, j₀, j₁, a₂⟩ := C.lift_square_first R ha z H.v H.first H.left H.right
  obtain ⟨T, sq, path⟩ := C.square R z H.v H.e H.datum y x j₀ j₁ a₂
  obtain ⟨J, hJ, d, g, o⟩ := natural_change y H.v (NatTrans.congr_app j₀ here) j₁ x H.e C.ends R.ends
    C.right R.right X.M.over X'.M.over Y.M.over Y'.M.over C.laws R.laws H.run.above H.run.start H.run.finish
  obtain ⟨B⟩ := C.branch R H.v H.e H.datum y x a₂ T path H.run J hJ d g o
  exact ⟨⟨i, j, y, x, a₀, p₀, p₁, T, sq, path, J, hJ, d, g, o, B⟩⟩

include hb in
theorem naturality (Y : Fiber Z h) (Y' : Fiber Z h') : Nonempty (Naturality Y Y' b) := by
  obtain ⟨w, u, v, e, S, l, r, _, t, ⟨U⟩⟩ := Y.natural Y' hb
  exact ⟨⟨hb, w, u, v, e, l, r, t, S, U⟩⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber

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


structure FunctionInput where
  left : Fiber Z (composite l h)
  right : Fiber Z (composite m k)
  proof : Fiber.Naturality left right (FunctionGraph.generic l m)

theorem function_input : Nonempty (FunctionInput Z h k l m) := by
  obtain ⟨P⟩ := fiber Z (composite l h)
  obtain ⟨Q⟩ := fiber Z (composite m k)
  obtain ⟨H⟩ := Fiber.naturality (generic_over l m) P Q
  exact ⟨⟨P, Q, H⟩⟩

variable {Z h k l m} (G : FunctionInput Z h k l m) {L : Presheaf.Context.{u+1}}
    {σ : L ⟶ K} {z : δ L ⟶ FunctionGraph.functions p q} (e : z ≫ FunctionGraph.base p q = delta σ)
    {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : c ≫ d = a) (w : c ≫ β = SectionSpace.atSquare p₀.flip (i := p) (q := q) z e)

include o w q₀ in
theorem FunctionInput.specialize :
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (z.app here)))
      (v : IsPullback y d b (delta (z.app here)))
      (P : Fiber Z (composite u (composite l h))) (Q : Fiber Z (composite v (composite m k)))
      (C : Fiber.Change u P G.left) (R : Fiber.Change v Q G.right),
      x ≫ i = α ∧ y ≫ j = β ∧ c ≫ y = x ≫ FunctionGraph.generic l m ∧
      Nonempty (Fiber.AtFunction C R c G.proof) := by
  obtain ⟨x, y, u, v, s, t, r₀⟩ := generic_square l m e p₀ q₀ o w
  obtain ⟨P⟩ := fiber Z (composite u (composite l h))
  obtain ⟨Q⟩ := fiber Z (composite v (composite m k))
  obtain ⟨C⟩ := Fiber.change u P G.left
  obtain ⟨R⟩ := Fiber.change v Q G.right
  exact ⟨x, y, u, v, P, Q, C, R, s, t, r₀, G.proof.at_function C R o r₀⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
