import SquareKit.Internal.Cubical.SmoothWideMotive

/-! Apply a universal rule over an ordinary parameter. The motive lives
on the entire pulled display and the branch on its pulled input. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Decoding
universe u
variable {A B W M T U X D Y : Ordinary.{u}} {i : A ⟶ B} {p : B ⟶ W}
    {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B} {r : X ⟶ W}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    {q : M ⟶ Y} {t : T ⟶ U} {Q : LocalOperations q} {L : LocalOperations t}
    (V : Universal i p t) (C : LocalCode Q L) (z : D ⟶ M)

abbrev pulledInput := k.lift a (c ≫ i) (e.w.trans (Category.assoc _ _ _).symm)

theorem pulledInput_base : pulledInput e k ≫ b = a := k.lift_fst _ _ _
theorem pulledInput_leaf : pulledInput e k ≫ d = c ≫ i := k.lift_snd _ _ _

structure Dependent where
  run : Run e k V C.code (z ≫ C.map)
  value : Y ⟶ M
  over : value ≫ q = 𝟙 _
  read : value ≫ C.map = run.result.value
  compute : pulledInput e k ≫ value = z

theorem dependent (h : z ≫ q = pulledInput e k) : Nonempty (Dependent e k V C z) := by
  have w : (z ≫ C.map) ≫ t = pulledInput e k ≫ C.code := by
    rw [Category.assoc, C.square.w, ← Category.assoc, h]
  obtain ⟨J⟩ := run e k (pulledInput_base e k) (pulledInput_leaf e k) V w
  have u : J.result.value ≫ t = 𝟙 _ ≫ C.code := (Run.output _ _ _ J).trans (Category.id_comp _).symm
  have l := C.square.lift_fst _ _ u
  have m := C.square.lift_snd _ _ u
  refine ⟨⟨J, _, m, l, C.square.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, l, Run.compute e k (pulledInput_base e k) (pulledInput_leaf e k) V J]
  · rw [Category.assoc, m, Category.comp_id, h]

namespace Dependent
variable {e k V C z} (J : Dependent e k V C z)
    {Z : Ordinary.{u}} {f : Z ⟶ X} {y : Z ⟶ B}

abbrev applyAt (h : f ≫ r = y ≫ p) := k.lift f y h ≫ J.value

theorem apply_over (h : f ≫ r = y ≫ p) :
    J.applyAt h ≫ q = k.lift f y h := by rw [applyAt, Category.assoc, J.over, Category.comp_id]

theorem apply_box {x : Z ⟶ A} (h : f ≫ r = x ≫ i ≫ p) :
    J.applyAt (h.trans (Category.assoc _ _ _).symm) = e.lift f x h ≫ z := by
  have l : k.lift f (x ≫ i) (h.trans (Category.assoc _ _ _).symm) = e.lift f x h ≫ pulledInput e k := by
    apply k.hom_ext
    · rw [k.lift_fst, Category.assoc, pulledInput_base, e.lift_fst]
    · rw [k.lift_snd, Category.assoc, pulledInput_leaf, ← Category.assoc, e.lift_snd]
  rw [applyAt, l, Category.assoc, J.compute]

end Dependent
end SquareKit.Cubical.SmoothModes.SectionSpace
