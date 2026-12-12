import SquareKit.Internal.Cubical.SmoothPointLine

/-! Flat of a display over a crisp context and its counit into a local display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Presheaf Points
universe u
variable {K : Context.{u}} {A : Ordinary.{u}} (p : A ⟶ δ K)

abbrev raw := constantMode.{u}.directImage ⋙ constantMode.inverseImage
abbrev space := trees (raw.map p)
abbrev display := baseMap (raw.map p)
abbrev box := includeLeaf (raw.map p)
abbrev eval (A : Ordinary.{u}) := constantMode.adjunction.counit.app A

theorem eval_constant (K : Context.{u}) : eval (δ K) = 𝟙 _ := by
  have h := constantMode.adjunction.left_triangle_components K
  erw [constant_unit, constantMode.inverseImage.map_id, Category.id_comp] at h
  exact h

theorem eval_over : eval A ≫ p = raw.map p := by
  have h := constantMode.adjunction.counit.naturality p
  change raw.map p ≫ eval (δ K) = eval A ≫ p at h
  erw [eval_constant, Category.comp_id] at h
  exact h.symm

theorem raw_eval {L : Context.{u}} {D : Ordinary.{u}} (z : δ L ⟶ D) :
    StageFilling.delta (z.app here) ≫ eval D = z := by
  have l := constantMode.adjunction.counit.naturality z
  change raw.map z ≫ eval D = eval (δ L) ≫ z at l
  erw [eval_constant, Category.id_comp] at l
  exact l

abbrev introMap {B : Context.{u}} (x : δ B ⟶ A) := raw.map x ≫ box p

theorem intro_over {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _) :
    introMap p x ≫ display p = 𝟙 _ := by
  erw [introMap, Category.assoc, box, display, leaf_over, ← raw.map_comp, hx, raw.map_id]

variable {p} (R : Patching (Projection.ofMap p)) {F : Composition p} (hF : F.Lawful)

def stages (hF : F.Lawful) : StageFilling (raw.map p) :=
  StageFilling.constant (p.app here) ((F.toStages hF).op here) ((F.toStages hF).lawful here)

abbrev lawful (hF : F.Lawful) := (stages hF).compose_lawful
abbrev filled (hF : F.Lawful) := Composition.onTrees_lawful _ (lawful hF)
abbrev patch (p : A ⟶ δ K) := treePatching (raw.map p)

def counit (R : Patching (Projection.ofMap p)) (hF : F.Lawful) : space p ⟶ A :=
  (algebraOfPatch R (eval A) (eval_over p) (Composition.homogeneous_lawful hF)).foldMap

theorem counit_over : counit R hF ≫ p = display p := Algebra.foldMap_over _
theorem counit_box : box p ≫ counit R hF = eval A := rfl
theorem beta {B : Context.{u}} (x : δ B ⟶ A) : introMap p x ≫ counit R hF = x := by
  erw [introMap, Category.assoc, counit_box]
  exact raw_eval x
end SquareKit.Cubical.SmoothModes.Flat
