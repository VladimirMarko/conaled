import SquareKit.Internal.Cubical.LocalFillingBridge
import SquareKit.Internal.Cubical.SourceBinding
import SquareKit.Internal.Cubical.FillingTransport

/-! Project a box through a map that varies over a represented cube.
Reading the chosen filler at the generic point commutes with both changes
of cube and substitutions of the original parameter. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.Presheaf
open CategoryTheory Opposite
universe u
namespace Observation
variable {D B Γ Δ : Context.{u}} {I J : Cubeᵒᵖ}

/-- An observation allowed to depend on a cube of shape I. -/
abbrev At (D B : Context.{u}) (I : Cubeᵒᵖ) :=
  contextFamily (representable.{u} I.unop) D ⟶ contextFamily (representable I.unop) B

def restrict (w : At D B I) (k : I ⟶ J) : At D B J :=
  Functor.whiskerLeft (representableMap k.unop).mapElements w

abbrev Box (D : Context.{u}) (φ : Cofibration Γ) :=
  OpenBox (contextFamily (total (interval Γ)) D) φ

variable {φ : Cofibration Γ} (b : Box D φ) (F : Filling (contextFamily terminal B))

def project (x : Γ.Elements) (w : At D B x.obj) :
    Box B (φ.reindex (represented x)) :=
  (b.reindex (represented x)).map (Functor.whiskerLeft (projection
    (interval (representable x.obj.unop))).mapElements w)

def result (x : Γ.Elements) (w : At D B x.obj) :=
  F.fill (terminalSub _) (φ.reindex (represented x)) (project b x w)

def read (x : (total (interval Γ)).Elements) (w : At D B x.obj) : B.obj x.obj :=
  (result b F (intervalBase x) w).val (intervalGeneric x)

theorem result_restrict (hF : F.Lawful) {x y : Γ.Elements} (f : x ⟶ y) (w : At D B x.obj) :
    (result b F x w).reindex (liftSub (interval _) (representableMap f.hom.unop)) =
      result b F y (restrict w f.hom) := by
  unfold result project
  rw [← represented_restrict f]
  exact (hF.uniform (terminalSub _) _ (project b x w) (representableMap f.hom.unop)).symm

theorem read_restrict (hF : F.Lawful) {x y : (total (interval Γ)).Elements}
    (f : x ⟶ y) (w : At D B x.obj) :
    B.map f.hom (read b F x w) = read b F y (restrict w f.hom) := by
  have e := result_restrict b F hF ((projection (interval Γ)).mapElements.map f) w
  exact ((result b F (intervalBase x) w).property (intervalChartHom f)).trans
    (congrArg (fun t => t.val (intervalGeneric y)) e)

theorem read_reindex (σ : Δ ⟶ Γ) (x : (total (interval Δ)).Elements) (w : At D B x.obj) :
    read (OpenBox.reindex b σ) F x w =
      read b F ((liftSub (interval Γ) σ).mapElements.obj x) w := by
  unfold read result project
  have e := represented_naturality σ (intervalBase x)
  change represented (intervalBase ((liftSub (interval Γ) σ).mapElements.obj x)) = _ at e
  rw [e]
  rfl

theorem read_tube (hF : F.Lawful) (x : (total (interval Γ)).Elements)
    (hx : φ.Full (intervalBase x)) (w : At D B x.obj) :
    read b F x w = w.app (representableGeneric x.obj.unop) (b.tube.val x hx) := by
  have h := (hF.fills (terminalSub _) _ (project b (intervalBase x) w)).2 (intervalGeneric x)
  have p : (φ.reindex (represented (intervalBase x))).Full
      (representableGeneric x.obj.unop) := by
    change φ.Full ((represented (intervalBase x)).mapElements.obj (representableGeneric x.obj.unop))
    exact (congrArg φ.Full (represented_generic_source (intervalBase x))).mpr hx
  refine (h p).trans (congrArg (w.app (representableGeneric x.obj.unop)) ?_)
  have e := b.tube.property (intervalEvaluation x) p
  exact (ConcreteCategory.congr_hom (D.map_id x.obj) _).symm.trans e

theorem read_base (hF : F.Lawful) (x : Γ.Elements) (w : At D B x.obj) :
    read b F ((endpointSub Γ false).mapElements.obj x) w =
      w.app (representableGeneric x.obj.unop) (b.base.val x) := by
  have h := (hF.fills (terminalSub _) _ (project b x w)).1
  refine (congrArg (fun t => t.val (representableGeneric x.obj.unop)) h).trans ?_
  apply congrArg (w.app (representableGeneric x.obj.unop))
  let g : (represented x).mapElements.obj (representableGeneric x.obj.unop) ⟶ x :=
    Functor.Elements.homMk (𝟙 _) (by
      change Γ.map (𝟙 x.obj) ((represented x).app x.obj ⟨𝟙 _⟩) = x.val
      rw [represented_id, Γ.map_id]
      rfl)
  exact (ConcreteCategory.congr_hom (D.map_id x.obj) _).symm.trans (b.base.property g)

abbrev advance {D : Context.{u}} (x : D.Elements) (k : x.obj ⟶ J) : D.Elements :=
  D.elementsMk J (D.map k x.val)

def advanceHom {D : Context.{u}} (x : D.Elements) (k : x.obj ⟶ J) : x ⟶ advance x k :=
  Functor.Elements.homMk k rfl

theorem read_eq {x y : (total (interval Γ)).obj J} (e : x = y)
    (w : At D B J) :
    read b F ((total (interval Γ)).elementsMk J x) w =
    read b F ((total (interval Γ)).elementsMk J y) w := by rw [e]

theorem read_advance (σ : Δ ⟶ Γ) (x : (total (interval Δ)).Elements) (k : x.obj ⟶ J)
    (w : At D B J) :
    read (φ := φ.reindex σ) (D := D) (OpenBox.reindex b σ) F (advance x k) w =
    read b F (advance ((liftSub (interval Γ) σ).mapElements.obj x) k) w := by
  rw [read_reindex]
  apply read_eq
  exact NatTrans.naturality_apply (liftSub (interval Γ) σ) k x.val

end Observation
end SquareKit.Cubical.Presheaf
