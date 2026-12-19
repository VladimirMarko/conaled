import SquareKit.Internal.Cubical.SmoothDiagonalTransport
import SquareKit.Internal.Cubical.SmoothCrispTriple

/-! Use the modeled exchange on the pair of generic endpoints to construct
a uniform section and its computation path at the local decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ (A.obj here)}
    {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {f : Flat.space (proj q a) ⟶ paths (Flat.display q) (introEnds q a)}
    (v : VerticalInverse (Flat.source q a) (Flat.target q a) f)

structure WithExchange (c : Extension (Flat.box p) (Flat.source q a)) where
  compare : paths (Flat.display q) (introEnds q a) ⟶ (singleton (intro_over p M.point)).total
  decode : c.space ⟶ (singleton (intro_over p M.point)).total
  inverse : VerticalInverse c.display (singleton (intro_over p M.point)).display decode
  square : IsPullback compare (Flat.target q a) (singleton (intro_over p M.point)).display (Flat.box p)
  line : (singleton (intro_over p M.point)).line compare = (Vertical.eval (𝟙 _)).post (Flat.change M.square)
  on_leaf : inverse.Restricts v c.unit compare
  base : (delta M.reflIndex ≫ Flat.inner c) ≫ c.display = introMap p x
  over : Flat.inner c ≫ c.display ≫ Flat.display p = delta (projection p q a)

variable {c : Extension (Flat.box p) (Flat.source q a)} {M v}
def WithExchange.presentation (H : M.WithExchange v c) (P : LocalOperations p) :
    Presentation (delta (projection p q a)) (delta M.reflIndex) (Flat.inner c)
      (c.display ≫ Flat.display p) :=
  ⟨H.over, inner_lifting c, Classical.choice (Centered.of_fiber c.filled
    (Flat.filled P.lawful) (intro_over p M.point) H.inverse H.base)⟩

variable (M v)
include P v in
theorem with_exchange (c : Extension (Flat.box p) (Flat.source q a)) :
    Nonempty (M.WithExchange v c) := by
  obtain ⟨n, g, V, h, l, e⟩ := match_inverse M.point M.square M.over M.left M.right v c.unit_square P
    ⟨_, c.filled, c.patch⟩
  have b : (delta M.reflIndex ≫ Flat.inner c) ≫ c.display = introMap p x :=
    boxed_point c.unit_square M.refl_over
  have o : Flat.inner c ≫ c.display ≫ Flat.display p = delta (projection p q a) := by
    erw [Flat.inner, Category.assoc, ← Category.assoc c.unit, c.unit_square.w,
      Category.assoc, ← Category.assoc, source, Flat.display, Flat.display, Flat.box, Flat.box, leaf_over, leaf_over]
    rfl
  exact ⟨⟨n, g, V, h, l, e, b, o⟩⟩

include P s v in
theorem present :
    ∃ (c : Extension (Flat.box p) (Flat.source q a))
      (_D : Presentation (delta (projection p q a)) (delta M.reflIndex) (Flat.inner c)
        (c.display ≫ Flat.display p)),
      Composition.pull c.filled c.unit_square = (sourceOps M.over (P.pull M.square).lawful).comp ∧
      c.patch.pull c.unit_square = (sourceOps M.over (P.pull M.square).lawful).patch ∧
      (delta M.reflIndex ≫ Flat.inner c) ≫ c.display = introMap p x := by
  obtain ⟨c, r, t⟩ := match_code M.square M.over P s
  obtain ⟨H⟩ := M.with_exchange P v c
  exact ⟨c, H.presentation P, r, t, H.base⟩

end SquareKit.Cubical.SmoothModes.Crisp.Marked

namespace SquareKit.Cubical.SmoothModes.Crisp.Identity
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp Mixed.Decoding
universe u
variable {A W B C : Ordinary.{u+1}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {f : Flat.space (proj r a) ⟶ paths (Flat.display r) (introEnds r a)}
    (v : VerticalInverse (source r a) (Flat.target r a) f)

include h P s v in
theorem uniform :
    Nonempty (Diagonal.Rule (p.app here) (Marked.projection q r a) M.reflIndex M.diagonal localMap.{u}) := by
  obtain ⟨c, R, _, _, _⟩ := M.present (P.pull h) (SmallFibers.pull s h) v
  obtain ⟨_, F⟩ := M.filled (P.pull h).lawful
  exact Diagonal.bind R localUniverse decoderOps F M.diagonal (Pair.stagesAt P.lawful).compose_lawful

def OnSquares (p : A ⟶ W) (q : B ⟶ δ (A.obj here)) (m : B ⟶ A)
    (r : C ⟶ δ (B.obj here)) (n : C ⟶ B) : Prop :=
  ∃ x a, ∃ M : Marked q x r n a, x ≫ m = Flat.eval A ∧
    Nonempty (Diagonal.Rule (p.app here) (Marked.projection q r a) M.reflIndex M.diagonal localMap.{u})

def HasRules (p : A ⟶ W) : Prop :=
  let q := pullback.snd p (raw.map p ≫ Flat.eval W)
  OnSquares p q (pullback.fst _ _) (pullback.snd q (delta (q.app here))) (pullback.fst _ _)

include P s in
theorem classified {i j} (k : IsPullback i p localMap.{u} j)
    {B C : Ordinary.{u+1}} {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} (t : IsPullback n r q (delta (q.app here))) :
    OnSquares p q m r n := by
  obtain ⟨x, a, e, M⟩ := Triple.generic h t
  let E := Pair.instanceAt (M.square.paste_horiz (h.paste_horiz k)) M.over Pair.localRule
  exact ⟨x, a, M, e, uniform h M P s E.inverse⟩

include P s in
theorem at_decoder {i j} (k : IsPullback i p localMap.{u} j) : HasRules p :=
  let q := pullback.snd p (raw.map p ≫ Flat.eval W)
  classified P s k (IsPullback.of_hasPullback p (raw.map p ≫ Flat.eval W))
    (IsPullback.of_hasPullback q (delta (q.app here)))

theorem generic : HasRules localMap.{u} :=
  at_decoder decoderOps (universal_small (forgetPatch ≫ underlying))
    (show IsPullback (𝟙 _) localMap localMap (𝟙 _) from IsPullback.of_horiz_isIso ⟨by simp⟩)

end SquareKit.Cubical.SmoothModes.Crisp.Identity

namespace SquareKit.Cubical.SmoothModes.Crisp.Triple
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Flat Diagonal
universe u
variable {W A B C : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (e : x ≫ m = Flat.eval A)

variable {V D E : Ordinary.{u}} {p' : D ⟶ V} {q' : E ⟶ δ (D.obj here)}
    {m' : E ⟶ D} {y : δ (D.obj here) ⟶ E}
    (h' : IsPullback m' q' p' (raw.map p' ≫ Flat.eval V))
    (e' : y ≫ m' = Flat.eval D)
    {f : A ⟶ D} {g : W ⟶ V} (k : IsPullback f p p' g)

variable {F : Ordinary.{u}} {r' : F ⟶ δ (E.obj here)} {n' : F ⟶ E} {b : Bool → (δ (E.obj here) ⟶ F)}
    (N : Marked q' y r' n' b)

variable {U D₀ : Ordinary.{u}} {d : D₀ ⟶ U}
    (R : Diagonal.Rule (p'.app here) (Marked.projection q' r' b) N.reflIndex N.diagonal d)
    (P : δ ((paths r a).obj here) ⟶ U) (z : δ (A.obj here) ⟶ D₀)
    (hz : z ≫ d = delta M.reflIndex ≫ P)

include h h' k e e' hz in
theorem specialize :
    ∃ (i : B ⟶ E) (j : C ⟶ F) (u : IsPullback j r r' (delta (i.app here)))
      (w : ∀ z, a z ≫ j = delta (i.app here) ≫ b z),
      IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧ j ≫ n' = n ≫ i ∧
      Diagonal.Application R (p.app here) (Marked.projection q r a) M.reflIndex
        (f.app here) (g.app here) ((pathMap u.w w).app here) P z := by
  obtain ⟨i, u, u', v⟩ := first_change h e h' e' N.point k M.point
  obtain ⟨j, w, o, l, c, a⟩ := M.change_paths N u v
  exact ⟨i, j, w, o, u, u', l,
    Diagonal.specialize N.diagonal (k.app here) c M.diagonal (NatTrans.congr_app a here) hz R⟩

end SquareKit.Cubical.SmoothModes.Crisp.Triple
