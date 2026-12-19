import Examples.SmoothFiberComparison
import SquareKit.Internal.Cubical.SmoothFiberAction

/-! Read both mapped recoveries in the original named comparison,
including the case of a free internal equivalence. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFiberAction
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Decoding PathCode
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A : Ordinary.{u+1}}
    {p : A ⟶ δ K} {s : K ⟶ F.codes} {f : A ⟶ F.total} {h : IsPullback f p F.family (delta s)}
    (X : Fiber Z h)

def Reads (L : Line A A) (H : Line (Flat.space p) (Flat.space p)) : Prop :=
  ∃ z : δ (A.obj here) ⟶ paths X.t X.ends,
    ((Vertical.eval z).post X.j).post X.l = L.reindex (Flat.eval A) ∧
    (H.reindex (Flat.box p)).post (Flat.change h) =
      ((Vertical.eval (introMap (proj N.t N.ends) (z ≫ pathMap X.right.w X.atEnd) ≫ Z.U.decode)).post
        (Flat.change N.marked.square)).post (Flat.change N.h)

theorem read {m : A ⟶ A} {L : Line A A} {H : Line (Flat.space p) (Flat.space p)}
    (e : X.Acts m L H) : Reads X L H := by
  obtain ⟨U, z, a, _, _, _, b, c⟩ := e
  refine ⟨z, (congrArg (Line.post · X.l) b).trans a, ?_⟩
  have t : Flat.change X.first ≫ Flat.change h = Flat.change X.left ≫ Flat.change N.h :=
    onMap_commute X.first.w N.h.w X.left.w h.w (NatTrans.congr_app h.w here).symm X.lift.symm
  rw [c, ← X.boxed_change]
  exact congrArg (X.boxed z).post t

variable {B : Ordinary.{u+1}} {q : B ⟶ δ K} {g : B ⟶ F.total} {v : K ⟶ F.codes}
    {k : IsPullback g q F.family (delta v)} (Y : Fiber Z k)

theorem specified {a : A ⟶ B} (V : VerticalInverse p q a) :
    ∃ W : VerticalInverse (Flat.display p) (Flat.display q) (mapped V.over),
      W.inv = mapped V.inv_over ∧ Reads X V.left W.left ∧ Reads Y V.right W.right := by
  obtain ⟨W, b, l, r⟩ := X.preserve Y V
  exact ⟨W, b, read X l, read Y r⟩

theorem free {z : δ K ⟶ EquivalenceSpace.total p q} (e : z ≫ EquivalenceSpace.display p q = 𝟙 _) :
    ∃ (a : A ⟶ B) (V : VerticalInverse p q a)
      (W : VerticalInverse (Flat.display p) (Flat.display q) (mapped V.over))
      (w : δ K ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display q)),
      EquivalenceSpace.Represents p q (𝟙 _) z p q a (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.Represents (Flat.display p) (Flat.display q) (𝟙 _) w
        (Flat.display p) (Flat.display q) (mapped V.over) (𝟙 _) (𝟙 _) ∧
      W.inv = mapped V.inv_over ∧ Reads X V.left W.left ∧ Reads Y V.right W.right := by
  obtain ⟨a, V, W, w, u, t, b, l, r⟩ := X.internal Y e
  exact ⟨a, V, W, w, u, t, b, read X l, read Y r⟩

end Examples.SmoothFiberAction
