import SquareKit.Internal.Cubical.SmoothInstanceTarget
import SquareKit.Internal.Cubical.SmoothPathExtension
import SquareKit.Internal.Cubical.SmoothPathChange
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Reapply the rule in a changed path display. Retain the induced
classification, both readings and the entire computation line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.AtType.PathResult
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    {E : AtType a b x} {T D : Ordinary.{u+1}} {q : T ⟶ D} {P : δ X ⟶ D}
    {m : Bool → (δ X ⟶ T)} {e : Along q P m}
    {Q : LocalOperations q} {s : SmallFibers.{u+1,u} q} {H : Line (δ A) T}
    (R : PathResult E e Q s H)
    {A' X' L' : Context.{u+1}} {a' : A' ⟶ L'} {b' : X' ⟶ A'} {x' : A' ⟶ X'}
    {l : L' ⟶ L} {i : A' ⟶ A} {j : X' ⟶ X}
    (h : IsPullback i a' a l) (k : IsPullback j b' b i)
    (hx : x' ≫ b' = 𝟙 _) (ex : x' ≫ j = i ≫ x)
    {T' D' : Ordinary.{u+1}} {q' : T' ⟶ D'} {P' : δ X' ⟶ D'}
    {m' : Bool → (δ X' ⟶ T')} (d : Along q' P' m')
    {f : T' ⟶ T} {g : D' ⟶ D} (t : IsPullback f q' q g)
    (u : ∀ n, m' n ≫ f = delta j ≫ m n)
    (H' : Line (δ A') T') (J : Line (δ X') T')
    (o : H'.Above q' (Line.const (delta x' ≫ P')))
    (v : J.Above q' (Line.const P'))
    (w : H'.post f = H.reindex (delta i)) (r : J.post f = R.line.reindex (delta j))

structure Reapplied (l : L' ⟶ L) (i : A' ⟶ A) (j : X' ⟶ X)
    (a' : A' ⟶ L') (b' : X' ⟶ A') (x' : A' ⟶ X') (f : T' ⟶ T)
    (H' : Line (δ A') T') (J : Line (δ X') T') where
  change : Along.Change d e f (delta j)
  datum : δ A' ⟶ d.total
  over : datum ≫ d.display = delta x'
  datum_eq : datum ≫ change.map = delta i ≫ R.datum
  read : d.line datum = H'
  term : Diagonal.Instance E.rule a' b' x' (l ≫ E.l) (i ≫ E.m) (j ≫ E.n)
    (change.map ≫ (classifyLocal (path_small e s) (Q.paths e)).map)
    (delta j ≫ (classifyLocal (path_small e s) (Q.paths e)).code) (𝟙 _) d.display datum
  parameter : term.parameter = l ≫ R.term.parameter
  first : term.firstMap = i ≫ R.term.firstMap
  path : term.pathMap = j ≫ R.term.pathMap
  value : term.value ≫ change.map = delta j ≫ R.term.value
  compute : term.beta.post change.map = R.term.beta.reindex (delta i)
  result : d.line term.value = J

variable {R d H' J} in
theorem Reapplied.square (B : R.Reapplied d l i j a' b' x' f H' J) :
    (d.line B.term.beta.traceMap).post f =
      (e.line R.term.beta.traceMap).reindex (cylinderMap (delta i)) := by
  rw [← B.change.line_map, ← Line.traceMap_post, B.compute]
  exact e.line_pre R.term.beta.traceMap (cylinderMap (delta i))

include h k hx ex t u o v w r in
theorem reapply : Nonempty (R.Reapplied d l i j a' b' x' f H' J) := by
  obtain ⟨⟨c⟩, _⟩ := Along.changes t u d e
  have z : (delta i ≫ R.datum) ≫ e.display = delta x' ≫ delta j := by
    rw [Category.assoc, R.over]
    exact congrArg delta ex.symm
  let y := c.square.lift _ _ z
  have y₀ : y ≫ c.map = delta i ≫ R.datum := c.square.lift_fst _ _ _
  have y₁ : y ≫ d.display = delta x' := c.square.lift_snd _ _ _
  obtain ⟨G, a₀, a₁, a₂, b₀, b₁⟩ := R.term.specialize_target E.first E.rest
    (classifyLocal (path_small e s) (Q.paths e)).square h k E.natural hx ex c.square
    ((Category.id_comp _).trans (Category.comp_id _).symm) y₀ (y₁.trans (Category.comp_id _).symm)
  refine ⟨⟨c, y, y₁, y₀, ?_, G, a₀, a₁, a₂, b₀, b₁, ?_⟩⟩
  · have p : (d.line y).post f = H'.post f := by
      rw [← c.line_map, y₀, Along.line_pre, R.read, w]
    have a : (d.line y).Above q' (Line.const (y ≫ d.display ≫ P')) := d.line_above y
    rw [← Category.assoc, y₁] at a
    apply Line.ext
    intro W I z n
    exact Types.ext_of_isPullback ((t.app W).app I)
      (congrArg (fun B => Line.val B z n) p) ((a z n).trans (o z n).symm)
  · have p : (d.line G.value).post f = J.post f := by
      rw [← c.line_map, b₀, Along.line_pre, r]
    have a : (d.line G.value).Above q' (Line.const (G.value ≫ d.display ≫ P')) := d.line_above _
    rw [← Category.assoc, G.over, Category.id_comp] at a
    apply Line.ext
    intro W I z n
    exact Types.ext_of_isPullback ((t.app W).app I)
      (congrArg (fun B => Line.val B z n) p) ((a z n).trans (v z n).symm)

end SquareKit.Cubical.SmoothModes.Crisp.AtType.PathResult

namespace SquareKit.Cubical.SmoothModes.Crisp.AtType.Extended
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    {E : AtType a b x} {T D Y : Ordinary.{u+1}} {q : T ⟶ D} {P : Y ⟶ D}
    {m : Bool → (Y ⟶ T)} {e : Along q P m} {ι : δ X ⟶ Y}
    {Q : LocalOperations q} {s : SmallFibers.{u+1,u} q} {H : Line (δ A) T}
    (U : Extended E e Q s H ι)
    {A' X' L' : Context.{u+1}} {a' : A' ⟶ L'} {b' : X' ⟶ A'} {x' : A' ⟶ X'}
    {l : L' ⟶ L} {i : A' ⟶ A} {j : X' ⟶ X}
    (h : IsPullback i a' a l) (k : IsPullback j b' b i)
    (hx : x' ≫ b' = 𝟙 _) (ex : x' ≫ j = i ≫ x)
    {T' D' Y' : Ordinary.{u+1}} {q' : T' ⟶ D'} {P' : Y' ⟶ D'}
    {m' : Bool → (Y' ⟶ T')} (d : Along q' P' m') {ι' : δ X' ⟶ Y'} {n : Y' ⟶ Y}
    {f : T' ⟶ T} {g : D' ⟶ D} (t : IsPullback f q' q g)
    (z : ι' ≫ n = delta j ≫ ι)
    {H' : Line (δ A') T'} {J : Line Y' T'}
    (o : H'.Above q' (Line.const (delta x' ≫ ι' ≫ P')))
    (v : J.Above q' (Line.const P')) (a₀ : J.atEnd false = m' false) (a₁ : J.atEnd true = m' true)
    (w : H'.post f = H.reindex (delta i)) (r : J.post f = U.line.reindex n)

include h k hx ex t z o v a₀ a₁ w r in
theorem reapply :
    Nonempty (U.branch.Reapplied (on_leaf (i := ι') d) l i j a' b' x' f H' (J.reindex ι')) := by
  have p : (J.reindex ι').post f = U.branch.line.reindex (delta j) := by
    rw [← U.restrict]
    exact (congrArg (Line.reindex · ι') r).trans (congrArg U.line.reindex z)
  refine U.branch.reapply h k hx ex _ t ?_ H' _ o (fun c n => v (atLabel ι' c) n) w p
  intro b
  have y := congrArg (fun L => Line.atEnd L b) p
  change (ι' ≫ J.atEnd b) ≫ f = delta j ≫ U.branch.line.atEnd b at y
  rw [U.branch.endpoint] at y
  cases b
  · rw [a₀] at y
    exact y
  · rw [a₁] at y
    exact y

end SquareKit.Cubical.SmoothModes.Crisp.AtType.Extended
