import SquareKit.Internal.Cubical.IntervalScaling
import SquareKit.Internal.Cubical.SmoothDescent

/-! Append a final arrow with weight t and meet the old weights with s.
The extended chain remains admissible on the union s = 1 or t = 1. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Chain
open CategoryTheory Opposite SmoothPresentationSite
variable {I J : Cubeᵒᵖ} {X Y Z W V : Siteᵒᵖ}

abbrev Weight (I : Cubeᵒᵖ) := Cube.Hom I.unop ⟨1⟩

def extend {X Y : Siteᵒᵖ} (s t : Weight I) (q : Y ⟶ Z) : Chain I X Y → Chain I X Z
  | .last r => .step (Cube.meet r s) q (.last t)
  | .step r f c => .step (Cube.meet r s) f (extend s t q c)

theorem extend_valid {s t : Weight I} (h : s = Cube.endpoint _ true ∨ t = Cube.endpoint _ true)
    (q : Y ⟶ Z) {c : Chain I X Y} (hc : c.Valid) : (extend s t q c).Valid := by
  rcases h with rfl | rfl
  · induction c with
    | last r => exact Or.inl ((Cube.meet_one r).trans hc)
    | step r f c ih =>
      exact Or.imp (fun hr => (Cube.meet_one r).trans hr) (ih q) hc
  · clear hc
    induction c with
    | last r => exact Or.inr rfl
    | step r f c ih => exact Or.inr (ih q)

theorem extend_subst (s t : Weight I) (q : Y ⟶ Z) (c : Chain I X Y) (k : I ⟶ J) :
    (extend s t q c).subst k =
      extend (Cube.comp k.unop s) (Cube.comp k.unop t) q (c.subst k) := by
  induction c with
  | last r => simp [subst, extend, Cube.comp_meet]
  | step r f c ih => simp [subst, extend, Cube.comp_meet, ih]

theorem omit_extension (q : Y ⟶ Z) (c : Chain I X Y) :
    Omit (extend (Cube.endpoint _ true) (Cube.endpoint _ false) q c) c (𝟙 _) q := by
  induction c with
  | last r =>
    simp only [extend, Cube.meet_one]
    exact .final r q
  | step r f c ih =>
    simpa [extend] using Omit.later r f (ih q)

/-- The former final deletion becomes an internal composition after
extension. Hence the two new chains end at the same stage. -/
theorem Omit.extend_right {c : Chain I X Y} {d : Chain I W V}
    {g : X ⟶ W} {h : V ⟶ Y} (e : Omit c d g h) (s t : Weight I) (q : Y ⟶ Z) :
    Omit (extend s t q c) (extend s t (h ≫ q) d) g (𝟙 _) := by
  induction e with
  | first f c =>
    simp only [extend, Cube.zero_meet, Category.id_comp]
    exact .first _ _
  | final r f =>
    simp only [extend, Cube.zero_meet]
    exact .later _ _ (.first _ _)
  | later r f e ih =>
    simp only [extend]
    exact .later _ _ (ih q)

theorem path_extend (s t : Weight I) (q : Y ⟶ Z) (c : Chain I X Y) :
    (extend s t q c).path = c.path ≫ q := by
  induction c with
  | last => simp [extend, path]
  | step r f c ih => simp [extend, path, ih]
end SquareKit.Cubical.SmoothModes.Chain
