import SquareKit.Internal.Cubical.SmoothRecenter
import SquareKit.Internal.Cubical.SmoothLocalLifting

/-! Pull back a fixed recentering and its square through a parameter change. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Recenter
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {W V T S : Ordinary.{u}} {p : T ⟶ W} {q : S ⟶ V}
    {x : W ⟶ T} {y : V ⟶ S} {f : T ⟶ S} {g : W ⟶ V}

namespace Centered
variable (C : Centered q y) (h : IsPullback f p q g) (u : x ≫ p = 𝟙 _) (v : x ≫ f = g ≫ y)

include h u v in
theorem pull :
    ∃ D : Centered p x, D.path.post f = C.path.reindex f ∧
      D.square.post f = C.square.reindex (cylinderMap g) := by
  have d : (C.path.reindex f).post q = (Line.const p).post g := by
    have a : C.path.post q = Line.const q := Line.ext C.over
    exact (congrArg (fun L => Line.reindex L f) a).trans (congrArg Line.const h.w)
  obtain ⟨L, l, r⟩ := Line.pullback h _ _ d
  have a : L.Above p (Line.const p) := fun z j => congrArg (fun K => Line.val K z j) r
  have m (j) : L.atEnd j ≫ f = f ≫ C.path.atEnd j := congrArg (fun K => Line.atEnd K j) l
  have s : L.atEnd false = p ≫ x := by
    apply h.hom_ext
    · rw [m, C.start, ← Category.assoc, h.w, Category.assoc, ← v, Category.assoc]
    · rw [Line.Above.atEnd a, Category.assoc, u, Category.comp_id]; rfl
  have t : L.atEnd true = 𝟙 _ := by
    apply h.hom_ext
    · rw [m, C.finish, Category.comp_id, Category.id_comp]
    · rw [Line.Above.atEnd a, Category.id_comp]; rfl
  let b := parameter (Extent.top W)
  have e : (C.square.reindex (cylinderMap g)).post q = (Line.const b).post g := by
    have k : C.square.post q = Line.const (parameter (Extent.top V)) := Line.ext C.vertical
    exact congrArg (fun L => Line.reindex L (cylinderMap g)) k
  obtain ⟨H, j, k⟩ := Line.pullback h _ _ e
  have n (i) : H.atEnd i ≫ f = cylinderMap g ≫ C.square.atEnd i :=
    congrArg (fun K => Line.atEnd K i) j
  have w (i) : H.atEnd i ≫ p = b := congrArg (fun K => Line.atEnd K i) k
  refine ⟨⟨u, L, a, s, t, H, fun z i => congrArg (fun K => Line.val K z i) k, ?_, ?_, ?_⟩, l, j⟩
  · apply h.hom_ext
    · rw [n, C.loop]
      have o : (L.reindex x).post f = (C.path.reindex y).reindex g :=
        (congrArg (fun R => Line.reindex R x) l).trans (congrArg C.path.reindex v)
      exact (congrArg Line.traceMap o).symm
    · rw [w]
      have z := congrArg (fun K => Line.reindex K x) r
      exact (congrArg Line.traceMap (z.trans (congrArg Line.const u))).symm
  · apply h.hom_ext
    · rw [n, C.flat]
      exact congrArg (b ≫ ·) v.symm
    · rw [w]
      exact (Category.comp_id b).symm.trans (congrArg (b ≫ ·) u.symm)
  · intro i
    apply Line.ext
    intro X I z t
    apply Types.ext_of_isPullback ((h.app X).app I)
    · have u' : (H.reindex (Vertical.insert W i)).post f = (Line.const x).post f :=
        (congrArg (fun K => Line.reindex K (Vertical.insert W i)) j).trans
          ((congrArg (fun K => Line.reindex K g) (C.fixed i)).trans (congrArg Line.const v.symm))
      exact congrArg (fun K => Line.val K z t) u'
    · exact (congrArg (fun K => Line.val K (atLabel (Vertical.insert W i) z) t) k).trans
        (congrArg (fun m => atLabel m z) u.symm)
end Centered

variable {X Y : Ordinary.{u}} {a : X ⟶ W} {b : Y ⟶ V}
    {z : W ⟶ X} {w : V ⟶ Y} {i : X ⟶ T} {j : Y ⟶ S} {m : X ⟶ Y}

structure Presentation (a : X ⟶ W) (z : W ⟶ X) (i : X ⟶ T) (p : T ⟶ W) where
  over : i ≫ p = a
  lifting : LocalLifting i
  center : Centered p (z ≫ i)

namespace Presentation
variable (R : Presentation b w j q)
    (h : IsPullback f p q g) (k : IsPullback m a b g) (u : z ≫ a = 𝟙 _)
    (v : z ≫ m = g ≫ w)

include h k u v in
theorem pull {G : Composition g} (hg : G.Lawful) :
    ∃ (i : X ⟶ T) (D : Presentation a z i p), IsPullback i m f j ∧
      D.center.path.post f = R.center.path.reindex f ∧
      D.center.square.post f = R.center.square.reindex (cylinderMap g) := by
  have e : (m ≫ j) ≫ q = a ≫ g := by rw [Category.assoc, R.over, k.w]
  let i := h.lift _ _ e
  have c : i ≫ f = m ≫ j := h.lift_fst _ _ _
  have d : i ≫ p = a := h.lift_snd _ _ _
  have l : IsPullback i m f j := IsPullback.of_right (by rw [d, R.over]; exact k.flip) c h.flip
  obtain ⟨C, r, t⟩ := R.center.pull h
    (show (z ≫ i) ≫ p = 𝟙 _ by rw [Category.assoc, d, u])
    (by rw [Category.assoc, c, ← Category.assoc, v, Category.assoc])
  exact ⟨i, ⟨d, LocalLifting.base_change R.lifting l (Composition.pull_lawful hg h.flip), C⟩, l, r, t⟩

end Presentation
end SquareKit.Cubical.SmoothModes.Recenter
