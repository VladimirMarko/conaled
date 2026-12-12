import SquareKit.Internal.Cubical.SmoothPathFiber
import SquareKit.Internal.Cubical.SmoothLeafHomotopy

/-! Contract the homotopy fibers of restriction. Lift the given path
and retain its suffix as the witness at each point of the lift. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Box PathStart IndexedTree
universe u
variable {W : Ordinary.{u}} {S T B E : Over W}

theorem zero_join {I : Cube} (r : Cube.Hom I ⟨1⟩) : Cube.join (Cube.endpoint I false) r = r := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => (Expr.Conv.join_comm _ _).trans (.join_zero (r i)))

def connection (S : Over W) : cylinderOver (cylinderOver S) ⟶ cylinderOver S :=
  Over.homMk ((((Line.fromTrace (𝟙 (cylinder S.left))).reindex (parameter (Extent.top S.left))).tail
    (axis (Extent.top S.left))).traceMap) rfl

theorem connection_zero (S : Over W) :
    endpoint _ false ≫ connection S = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  exact Side.ext rfl (Cube.join_zero z.r)

theorem connection_one (S : Over W) :
    endpoint _ true ≫ connection S = forget S ≫ endpoint S true := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  exact Side.ext rfl (Cube.join_one z.r)

theorem zero_connection (S : Over W) :
    under (endpoint _ false) ≫ connection S = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  exact Side.ext rfl (zero_join z.r)

theorem one_connection (S : Over W) :
    under (endpoint _ true) ≫ connection S = forget S ≫ endpoint S true := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  exact Side.ext rfl (Cube.one_join z.r)

variable (r : E ⟶ B)

def suffix : cylinderOver (fiber r) ⟶ freePaths B :=
  (trace _ _).symm (connection _ ≫ path r)

theorem suffix_start : suffix r ≫ atEnd B false = path r := by
  rw [atEnd_apply, suffix, Equiv.apply_symm_apply, ← Category.assoc, connection_zero, Category.id_comp]

theorem suffix_end : suffix r ≫ atEnd B true = forget _ ≫ target r := by
  rw [atEnd_apply, suffix, Equiv.apply_symm_apply, ← Category.assoc, connection_one,
    Category.assoc, path_one]

theorem suffix_zero : endpoint _ false ≫ suffix r = witness r := by
  apply (trace _ _).injective
  rw [trace_pre, suffix, Equiv.apply_symm_apply, ← Category.assoc, zero_connection, Category.id_comp]
  rfl

theorem suffix_one : endpoint _ true ≫ suffix r = target r ≫ constant B := by
  apply (trace _ _).injective
  rw [trace_pre, suffix, Equiv.apply_symm_apply, ← Category.assoc, one_connection,
    Category.assoc, path_one, trace_pre, constant, Equiv.apply_symm_apply, under_forget]

theorem contract_of_lift (s : B ⟶ E) (e : s ≫ r = 𝟙 _)
    (K : cylinderOver (fiber r) ⟶ E) (h : K ≫ r = path r)
    (z : endpoint _ false ≫ K = source r) (o : endpoint _ true ≫ K = target r ≫ s) :
    ∃ H : cylinderOver (fiber r) ⟶ fiber r, H ≫ target r = forget _ ≫ target r ∧
      endpoint _ false ≫ H = 𝟙 _ ∧ endpoint _ true ≫ H = target r ≫ center r s e ∧
      H ≫ witness r = suffix r := by
  let H := pullback.lift K (suffix r) (h.trans (suffix_start r).symm)
  refine ⟨H, ?_, ?_, ?_, pullback.lift_snd _ _ _⟩
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (suffix_end r)
  · apply pullback.hom_ext
    · rw [Category.assoc, show H ≫ _ = K from pullback.lift_fst _ _ _, z, Category.id_comp]
    · rw [Category.assoc, show H ≫ _ = suffix r from pullback.lift_snd _ _ _, suffix_zero, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, center, pullback.lift_fst, o, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, center, pullback.lift_snd, suffix_one, pullback.lift_snd]
end SquareKit.Cubical.SmoothModes.SectionSpace

namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory SectionSpace
universe u
variable {A W M : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ trees π}

theorem restriction_contraction (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful) :
    let r := restrictSections π q
    let c := center r (extendSections R hF) (extendSections_restrictSections R hF)
    ∃ H : cylinderOver (fiber r) ⟶ fiber r, H ≫ target r = SectionSpace.forget _ ≫ target r ∧
      endpoint _ false ≫ H = 𝟙 _ ∧ endpoint _ true ≫ H = target r ≫ c ∧
      H ≫ witness r = suffix r := by
  let r := restrictSections π q
  let x : Bool → (fiber r ⟶ sectionSpace π q) :=
    fun b => if b then target r ≫ extendSections R hF else source r
  have e (b : Bool) : endpoint _ b ≫ path r = onLeaves (x b) := by
    rw [← restrictSections_apply]
    cases b
    · exact path_zero r
    · change _ = (target r ≫ extendSections R hF) ≫ restrictSections π q
      rw [Category.assoc, extendSections_restrictSections, Category.comp_id, path_one]
  obtain ⟨K,h,u⟩ := lift_trace R hF x _ e
  exact contract_of_lift r (extendSections R hF) (extendSections_restrictSections R hF)
    K ((restrictSections_apply K).trans u) (h false) (h true)

end SquareKit.Cubical.SmoothModes.IndexedTree
