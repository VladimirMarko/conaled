import SquareKit.Internal.Cubical.SmoothFixedHomotopy

/-! Flat on a specified inverse and both recovery paths.
The source and target each retain their chosen box-path application. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K : Context.{u+1}} {A D : Ordinary.{u+1}} {p : A ⟶ δ K} {d : D ⟶ δ K}

structure Action (d : D ⟶ δ K) where
  B : Ordinary.{u+1}
  C : Ordinary.{u+1}
  q : B ⟶ δ (D.obj here)
  n : B ⟶ D
  x : δ (D.obj here) ⟶ B
  e : IsPullback n q d (delta (d.app here))
  y : x ≫ n = Flat.eval D
  t : C ⟶ δ (B.obj here)
  m : C ⟶ B
  a : Bool → (δ (B.obj here) ⟶ C)
  M : Marked q x t m a
  E : AtType (d.app here) (Marked.projection q t a) M.reflIndex
  Q : LocalOperations d
  s : SmallFibers.{u+1,u} d
  c : Extension (Flat.box q) (source t a)
  b : δ (D.obj here) ⟶ M.boxPaths.total
  branch : M.Branch E (Q.pull e) (SmallFibers.pull s e) c b

namespace Action
section
variable (Y : Action d) {f g : A ⟶ D} (hf : f ≫ d = p) (hg : g ≫ d = p)
    (L : Line A D) (o : L.Above d (Line.const p))
    (l : L.atEnd false = f) (r : L.atEnd true = g)

def Acts (H : Line (Flat.space p) (Flat.space d)) : Prop :=
    ∃ (U : Line (δ (A.obj here)) Y.B) (z : δ (A.obj here) ⟶ paths Y.t Y.a),
      U.post Y.n = L.reindex (Flat.eval A) ∧ U.Above Y.q (Line.const (raw.map f)) ∧
      U.atEnd false = raw.map f ≫ Y.x ∧ z ≫ proj Y.t Y.a = raw.map (U.atEnd true) ∧
      (Vertical.eval z).post Y.m = U ∧ H.reindex (Flat.box p) =
        (Y.M.boxed Y.E (Y.Q.pull Y.e) (SmallFibers.pull Y.s Y.e) Y.c Y.branch z).post (Flat.change Y.e)

include o l r in
theorem lift_line :
    ∃ H : Line (Flat.space p) (Flat.space d), H.Above (Flat.display d) (Line.const (Flat.display p)) ∧
      H.atEnd false = mapped hf ∧ H.atEnd true = mapped hg ∧ Y.Acts (f := f) L H := by
  obtain ⟨H, U, z, h, j, k, t⟩ := fixed_homotopy Y.e Y.y Y.M Y.E Y.Q Y.s Y.c Y.branch hf hg L o l r
  exact ⟨H, h, j, k, U, z, t⟩

end

variable (X : Action p) (Y : Action d) {f : A ⟶ D} (v : VerticalInverse p d f)

theorem preserve_by {P : Line (Flat.space p) (Flat.space p) → Prop}
    {T : Line (Flat.space d) (Flat.space d) → Prop}
    (left : ∃ L : Line (Flat.space p) (Flat.space p),
      L.Above (Flat.display p) (Line.const (Flat.display p)) ∧
      L.atEnd false = mapped (f := f ≫ v.inv) (d := p) (p := p)
        (by rw [Category.assoc, v.inv_over, v.over]) ∧
      L.atEnd true = mapped (p := p) (Category.id_comp p) ∧ P L)
    (right : ∃ R : Line (Flat.space d) (Flat.space d),
      R.Above (Flat.display d) (Line.const (Flat.display d)) ∧
      R.atEnd false = mapped (f := v.inv ≫ f) (d := d) (p := d)
        (by rw [Category.assoc, v.over, v.inv_over]) ∧
      R.atEnd true = mapped (p := d) (Category.id_comp d) ∧ T R) :
    ∃ V : VerticalInverse (Flat.display p) (Flat.display d) (mapped v.over),
      V.inv = mapped v.inv_over ∧ P V.left ∧ T V.right := by
  obtain ⟨L, o, l, r, h⟩ := left
  obtain ⟨R, u, a, b, k⟩ := right
  exact ⟨⟨mapped_over v.over, mapped v.inv_over, mapped_over v.inv_over, L, o,
    l.trans (mapped_comp v.over v.inv_over), r.trans (onMap_id p), R, u,
    a.trans (mapped_comp v.inv_over v.over), b.trans (onMap_id d)⟩, rfl, h, k⟩

theorem preserve :
    ∃ V : VerticalInverse (Flat.display p) (Flat.display d) (mapped v.over),
      V.inv = mapped v.inv_over ∧ X.Acts (f := f ≫ v.inv) v.left V.left ∧
      Y.Acts (f := v.inv ≫ f) v.right V.right := by
  refine preserve_by v (P := X.Acts (f := f ≫ v.inv) v.left) (T := Y.Acts (f := v.inv ≫ f) v.right) ?_ ?_
  · exact X.lift_line (f := f ≫ v.inv) (g := 𝟙 A)
      (by rw [Category.assoc, v.inv_over, v.over]) (Category.id_comp _) v.left v.left_over v.left_start v.left_finish
  · exact Y.lift_line (f := v.inv ≫ f) (g := 𝟙 D)
      (by rw [Category.assoc, v.over, v.inv_over]) (Category.id_comp _) v.right v.right_over v.right_start v.right_finish

open Decoding

/-- Start with a proof over the specified function, preserving that
function in the conclusion and exhibiting the two lifted lines. -/
theorem preserve_isEquiv {z : δ K ⟶ EquivalenceSpace.total p d}
    (e : EquivalenceSpace.Represents p d (𝟙 _) z p d f (𝟙 _) (𝟙 _)) :
    ∃ (v : VerticalInverse p d f)
      (V : VerticalInverse (Flat.display p) (Flat.display d) (mapped v.over))
      (w : δ K ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display d)),
      EquivalenceSpace.Represents (Flat.display p) (Flat.display d) (𝟙 _) w
        (Flat.display p) (Flat.display d) (mapped v.over) (𝟙 _) (𝟙 _) ∧
      V.inv = mapped v.inv_over ∧ X.Acts (f := f ≫ v.inv) v.left V.left ∧
      Y.Acts (f := v.inv ≫ f) v.right V.right := by
  obtain ⟨o, _, _, _, hx, hy, a, _, _⟩ := e
  obtain ⟨v⟩ := LineTransport.Read.inverse hx hy (FunctionGraph.over p d) z rfl o a
  obtain ⟨V, i⟩ := preserve X Y v
  obtain ⟨w, k⟩ := EquivalenceSpace.represents V (Flat.filled Y.Q.lawful) (Flat.filled X.Q.lawful)
  exact ⟨v, V, w, k, i⟩

theorem preserve_internal {z : δ K ⟶ EquivalenceSpace.total p d}
    (e : z ≫ EquivalenceSpace.display p d = 𝟙 _) :
    ∃ (f : A ⟶ D) (v : VerticalInverse p d f)
      (V : VerticalInverse (Flat.display p) (Flat.display d) (mapped v.over))
      (w : δ K ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display d)),
      EquivalenceSpace.Represents p d (𝟙 _) z p d f (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.Represents (Flat.display p) (Flat.display d) (𝟙 _) w
        (Flat.display p) (Flat.display d) (mapped v.over) (𝟙 _) (𝟙 _) ∧
      V.inv = mapped v.inv_over ∧ X.Acts (f := f ≫ v.inv) v.left V.left ∧
      Y.Acts (f := v.inv ≫ f) v.right V.right := by
  have l : IsPullback (𝟙 A) p p (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have r : IsPullback (𝟙 D) d d (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨f, u, _⟩ := LineTransport.read l r z e
  obtain ⟨v, V, w, k⟩ := preserve_isEquiv X Y u
  exact ⟨f, v, V, w, u, k⟩

end Action
end SquareKit.Cubical.SmoothModes.Crisp
