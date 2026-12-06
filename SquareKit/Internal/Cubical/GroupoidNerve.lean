import SquareKit.Internal.Cubical.CartesianGroupoidNerve
import SquareKit.Internal.Cubical.CartesianDependentFilling
import SquareKit.Internal.Cubical.CartesianRealization
import SquareKit.Internal.Cubical.Filling
import SquareKit.Internal.Cubical.CartesianSmallFamilyClassification
/-! Original and Cartesian small group-nerve admissions, with their actual restriction comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf
open CategoryTheory
open Cartesian (Vertex GroupSystem dmVertex dmVertices dmVertex_comp dmVertices_comp)
universe u
namespace GroupNerve
def vertexPoint {Γ : Context.{u}} (x : Γ.Elements) (v : Vertex x.obj.unop.dimension) : Γ.Elements :=
  Γ.elementsMk (.op ⟨0⟩) (Γ.map (Quiver.Hom.op (dmVertex v)) x.val)

def vertexHom {Γ : Context.{u}} (x : Γ.Elements) (v : Vertex x.obj.unop.dimension) :
    x ⟶ vertexPoint x v := Functor.Elements.homMk (Quiver.Hom.op (dmVertex v)) rfl

def emptyVertex : Vertex 0 := Fin.elim0

theorem vertexPoint_natural {Γ : Context.{u}} {x y : Γ.Elements} (f : x ⟶ y)
    (v : Vertex y.obj.unop.dimension) : vertexPoint y v = vertexPoint x (dmVertices f.hom.unop v) := by
  apply congrArg (Γ.elementsMk (.op ⟨0⟩))
  change Γ.map (Quiver.Hom.op (dmVertex v)) y.val =
    Γ.map (Quiver.Hom.op (dmVertex (dmVertices f.hom.unop v))) x.val
  rw [← f.map_val]
  have hc : f.hom ≫ Quiver.Hom.op (dmVertex v) =
      Quiver.Hom.op (dmVertex (dmVertices f.hom.unop v)) :=
    congrArg Quiver.Hom.op (dmVertex_comp v f.hom.unop)
  rw [← types_comp_apply, ← Γ.map_comp, hc]

theorem map_vertex_natural {Γ : Context.{u}} {x y : Γ.Elements} (f : x ⟶ y)
    (v : Vertex y.obj.unop.dimension) :
    Γ.map (Quiver.Hom.op (dmVertex v)) y.val =
      Γ.map (Quiver.Hom.op (dmVertex (dmVertices f.hom.unop v))) x.val := by
  rw [← f.map_val]
  have hc : f.hom ≫ Quiver.Hom.op (dmVertex v) =
      Quiver.Hom.op (dmVertex (dmVertices f.hom.unop v)) :=
    congrArg Quiver.Hom.op (dmVertex_comp v f.hom.unop)
  rw [← types_comp_apply, ← Γ.map_comp, hc]

variable (G : Type u) [Group G]

def family (Γ : Context.{u}) : Family Γ where
  obj x := GroupSystem G (Vertex x.obj.unop.dimension)
  map f := TypeCat.ofHom (fun T => T.reindex (dmVertices f.hom.unop))
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro T
    exact congrArg T.reindex (funext (dmVertices_comp g.hom.unop f.hom.unop))

variable {G}
namespace Fill
variable {Γ : Context.{u}} {φ : Cofibration Γ}
  (fallback : G) (b : OpenBox (family G (total (interval Γ))) φ)

abbrev line (x : Γ.Elements) (v : Vertex x.obj.unop.dimension) (hv : φ.Full (vertexPoint x v)) :=
  (b.tube.val (freshExtension (vertexPoint x v)) (φ.full_natural (freshBaseHom _) hv)).reindex
    (fun z : Bool => (fun _ : Fin 1 => z))

def closedLine (γ : Γ.obj (.op ⟨0⟩)) (h : φ.Full (Γ.elementsMk (.op ⟨0⟩) γ)) :
    GroupSystem G Bool :=
  (b.tube.val (freshExtension (Γ.elementsMk (.op ⟨0⟩) γ))
    (φ.full_natural (freshBaseHom _) h)).reindex (fun z : Bool => (fun _ : Fin 1 => z))

theorem line_natural {x y : Γ.Elements} (f : x ⟶ y)
    (v : Vertex y.obj.unop.dimension) (hy : φ.Full (vertexPoint y v))
    (hx : φ.Full (vertexPoint x (dmVertices f.hom.unop v))) :
    line b y v hy = line b x (dmVertices f.hom.unop v) hx := by
  have he := map_vertex_natural f v
  change closedLine b _ hy = closedLine b _ hx
  have hh : (⟨Γ.map (Quiver.Hom.op (dmVertex v)) y.val, hy⟩ :
      {γ : Γ.obj (.op ⟨0⟩) // φ.Full (Γ.elementsMk (.op ⟨0⟩) γ)}) =
      ⟨Γ.map (Quiver.Hom.op (dmVertex (dmVertices f.hom.unop v))) x.val, hx⟩ := Subtype.ext he
  exact congrArg (fun z : {γ : Γ.obj (.op ⟨0⟩) // φ.Full (Γ.elementsMk (.op ⟨0⟩) γ)} =>
    closedLine b z.val z.property) hh

noncomputable def vertical (x : Γ.Elements) (vz : Vertex x.obj.unop.dimension × Bool) : G := by
  classical
  exact if hv : φ.Full (vertexPoint x vz.1) then
    (line b x vz.1 hv).arrow false vz.2 else if false = vz.2 then 1 else fallback

noncomputable def system (x : Γ.Elements) : GroupSystem G (Vertex x.obj.unop.dimension × Bool) :=
  ((b.base.val x).reindex Prod.fst).conjugate (vertical fallback b x)

theorem vertical_source (x : Γ.Elements) (v : Vertex x.obj.unop.dimension) :
    vertical fallback b x (v, false) = 1 := by
  classical
  unfold vertical
  split
  · exact GroupSystem.identity _ _
  · simp

theorem system_source (x : Γ.Elements) :
    (system fallback b x).reindex (fun v => (v, false)) = b.base.val x := by
  ext v w
  change (vertical fallback b x (v, _))⁻¹ * (b.base.val x).arrow v w * vertical fallback b x (w, _) = _
  simp [vertical_source]

theorem vertical_natural {x y : Γ.Elements} (f : x ⟶ y)
    (vz : Vertex y.obj.unop.dimension × Bool) :
    vertical fallback b y vz = vertical fallback b x (dmVertices f.hom.unop vz.1, vz.2) := by
  classical
  have hp := vertexPoint_natural f vz.1
  unfold vertical
  by_cases hy : φ.Full (vertexPoint y vz.1)
  · have hx : φ.Full (vertexPoint x (dmVertices f.hom.unop vz.1)) := hp ▸ hy
    rw [dite_eq_left hy, dite_eq_left hx, line_natural b f vz.1 hy hx]
  · have hx : ¬φ.Full (vertexPoint x (dmVertices f.hom.unop vz.1)) := fun h => hy (hp.symm ▸ h)
    rw [dite_eq_right hy, dite_eq_right hx]

theorem system_natural {x y : Γ.Elements} (f : x ⟶ y) :
    system fallback b y = (system fallback b x).reindex (fun vz : Vertex y.obj.unop.dimension × Bool =>
      (dmVertices f.hom.unop vz.1, vz.2)) := by
  ext v w
  change (vertical fallback b y v)⁻¹ * (b.base.val y).arrow v.1 w.1 * vertical fallback b y w = _
  rw [vertical_natural fallback b f v, vertical_natural fallback b f w, ← b.base.property f]
  rfl

noncomputable def value (x : (total (interval Γ)).Elements) :
    GroupSystem G (Vertex x.obj.unop.dimension) :=
  (system fallback b ((projection (interval Γ)).mapElements.obj x)).reindex
    (fun v => (v, dmVertices x.val.2.down v 0))

theorem value_source (x : Γ.Elements) :
    value fallback b ((endpointSub Γ false).mapElements.obj x) = b.base.val x := system_source fallback b x

theorem value_natural {x y : (total (interval Γ)).Elements} (f : x ⟶ y) :
    (value fallback b x).reindex (dmVertices f.hom.unop) = value fallback b y := by
  let g := (projection (interval Γ)).mapElements.map f
  have hs := system_natural fallback b g
  have hi : Cube.comp f.hom.unop x.val.2.down = y.val.2.down := by
    have h := (Sigma.mk.inj f.map_val).2
    exact congrArg ULift.down (eq_of_heq h)
  unfold value
  rw [hs]
  apply congrArg (GroupSystem.reindex (system fallback b ((projection (interval Γ)).mapElements.obj x)))
  funext v
  apply Prod.ext
  · rfl
  have he := congrArg (fun z => dmVertices z v 0) hi
  exact (congrArg (fun w => w 0) (dmVertices_comp f.hom.unop x.val.2.down v)).symm.trans he

noncomputable def fillSection : Term (family G (total (interval Γ))) where
  val := value fallback b
  property := value_natural fallback b

def vertexPair {n : Nat} (vz : Vertex n × Bool) : Vertex (n+1) := Fin.cases vz.2 vz.1

def genericSystem (x : Γ.Elements) (hx : φ.Full x) :
    GroupSystem G (Vertex x.obj.unop.dimension × Bool) :=
  (b.tube.val (freshExtension x) (φ.full_natural (freshBaseHom x) hx)).reindex vertexPair

theorem genericSystem_source (x : Γ.Elements) (hx : φ.Full x) :
    (genericSystem b x hx).reindex (fun v => (v, false)) = b.base.val x := by
  have ht := b.tube.property (intervalArgument (𝟙 x) ((endpoint Γ false).val x))
    (φ.full_natural (freshBaseHom x) hx)
  have he : dmVertices (intervalArgument (𝟙 x) ((endpoint Γ false).val x)).hom.unop =
      fun v => vertexPair (v, false) := by
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  change (b.tube.val (freshExtension x) _).reindex _ = _ at ht
  rw [he] at ht
  exact ht.trans (b.boundary x hx)

theorem genericSystem_line (x : Γ.Elements) (hx : φ.Full x)
    (v : Vertex x.obj.unop.dimension) :
    (genericSystem b x hx).reindex (fun z => (v,z)) =
      line b x v (φ.full_natural (vertexHom x v) hx) := by
  let a := vertexPoint x v
  let k := intervalArgument (vertexHom x v ≫ freshBaseHom a) ⟨Cube.fresh a.obj.unop⟩
  have ht := b.tube.property k (φ.full_natural (freshBaseHom x) hx)
  have he : (fun z : Bool => dmVertices k.hom.unop (fun _ => z)) =
      fun z => vertexPair (v,z) := by
    funext z i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hp := congrArg (fun w => w j.succ)
        (Cartesian.dmVertices_pair (Cube.drop (⟨0⟩ : Cube) ≫ dmVertex v)
          (Cube.fresh (⟨0⟩ : Cube)) (fun _ => z))
      change dmVertices k.hom.unop (fun _ => z) j.succ = v j
      apply hp.trans
      have hc := congrArg (fun w => w j)
        (dmVertices_comp (Cube.drop (⟨0⟩ : Cube)) (dmVertex v) (fun _ => z))
      apply hc.trans
      change SourceVertexExpr.eval _ (SourceVertexExpr.endpoint (v j)) = v j
      cases v j <;> rfl
  have h := congrArg (fun T : GroupSystem G (Vertex 1) =>
    T.reindex (fun z : Bool => (fun _ : Fin 1 => z))) ht
  change (b.tube.val (freshExtension x) _).reindex _ = _ at h
  exact (congrArg (GroupSystem.reindex (b.tube.val (freshExtension x)
    (φ.full_natural (freshBaseHom x) hx))) he).symm.trans h

theorem vertical_tube (x : Γ.Elements) (hx : φ.Full x)
    (vz : Vertex x.obj.unop.dimension × Bool) :
    vertical fallback b x vz = (genericSystem b x hx).arrow
      (vz.1, false) vz := by
  classical
  unfold vertical
  rw [dite_eq_left (φ.full_natural (vertexHom x vz.1) hx)]
  exact (congrArg (fun T => T.arrow false vz.2)
    (genericSystem_line b x hx vz.1)).symm

theorem system_tube (x : Γ.Elements) (hx : φ.Full x) :
    system fallback b x = genericSystem b x hx := by
  have h := (genericSystem b x hx).conjugate_from_system
    (fun vz => (vz.1, false))
  rw [← h]
  ext v w
  change (vertical fallback b x v)⁻¹ * (b.base.val x).arrow v.1 w.1 * vertical fallback b x w = _
  rw [vertical_tube fallback b x hx v, vertical_tube fallback b x hx w, ← genericSystem_source b x hx]
  rfl

theorem value_tube (x : (total (interval Γ)).Elements)
    (hx : φ.Full ((projection (interval Γ)).mapElements.obj x)) :
    value fallback b x = b.tube.val x hx := by
  let a := (projection (interval Γ)).mapElements.obj x
  have ht := b.tube.property (intervalArgument (𝟙 a) x.val.2)
    (φ.full_natural (freshBaseHom a) hx)
  have he : dmVertices (intervalArgument (𝟙 a) x.val.2).hom.unop =
      fun v => vertexPair (v, dmVertices x.val.2.down v 0) := by
    funext v
    change dmVertices (Cube.pair (Cube.identity x.obj.unop) x.val.2.down) v = _
    exact Cartesian.dmVertices_pair (Cube.identity x.obj.unop) x.val.2.down v
  unfold value
  rw [system_tube fallback b a hx]
  exact (congrArg (GroupSystem.reindex (b.tube.val (freshExtension a)
    (φ.full_natural (freshBaseHom a) hx))) he).symm.trans ht

theorem fillSection_fills : b.Fills (fillSection fallback b) := by
  constructor
  · apply Term.ext
    exact value_source fallback b
  · exact value_tube fallback b

theorem vertexPoint_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ)
    (x : Δ.Elements) (v : Vertex x.obj.unop.dimension) :
    σ.mapElements.obj (vertexPoint x v) = vertexPoint (σ.mapElements.obj x) v := by
  apply congrArg (Γ.elementsMk (.op ⟨0⟩))
  exact σ.naturality_apply (Quiver.Hom.op (dmVertex v)) x.val

theorem freshExtension_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) (x : Δ.Elements) :
    (liftSub (interval _) σ).mapElements.obj (freshExtension x) = freshExtension (σ.mapElements.obj x) := by
  apply congrArg ((total (interval Γ)).elementsMk (.op (Cube.extend x.obj.unop)))
  apply Sigma.ext
  · exact σ.naturality_apply (dropOpp x.obj) x.val
  · rfl

private theorem tube_val_heq {x y : (total (interval Γ)).Elements} (h : x = y)
    (hx : φ.Full ((projection (interval Γ)).mapElements.obj x))
    (hy : φ.Full ((projection (interval Γ)).mapElements.obj y)) :
    HEq (b.tube.val x hx) (b.tube.val y hy) := by
  subst y
  rfl

theorem line_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) (x : Δ.Elements)
    (v : Vertex x.obj.unop.dimension)
    (hx : (φ.reindex σ).Full (vertexPoint x v))
    (hy : φ.Full (vertexPoint (σ.mapElements.obj x) v)) :
    line (b.reindex σ) x v hx = line b (σ.mapElements.obj x) v hy := by
  have hp := vertexPoint_reindex σ x v
  have hf := (freshExtension_reindex σ (vertexPoint x v)).trans
    (congrArg freshExtension hp)
  unfold line
  change (b.tube.val _ _).reindex _ = (b.tube.val _ _).reindex _
  have he : HEq (b.tube.val ((liftSub (interval _) σ).mapElements.obj (freshExtension (vertexPoint x v)))
      ((φ.reindex σ).full_natural (freshBaseHom (vertexPoint x v)) hx))
      (b.tube.val (freshExtension (vertexPoint (σ.mapElements.obj x) v))
        (φ.full_natural (freshBaseHom _) hy)) := tube_val_heq b hf _ _
  exact congrArg (fun T : GroupSystem G (Vertex 1) => T.reindex (fun z : Bool => fun _ => z))
    (eq_of_heq he)

theorem vertical_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) (x : Δ.Elements)
    (vz : Vertex x.obj.unop.dimension × Bool) :
    vertical fallback (b.reindex σ) x vz = vertical fallback b (σ.mapElements.obj x) vz := by
  classical
  have hp := vertexPoint_reindex σ x vz.1
  unfold vertical
  by_cases hx : (φ.reindex σ).Full (vertexPoint x vz.1)
  · have hy : φ.Full (vertexPoint (σ.mapElements.obj x) vz.1) := hp ▸ hx
    rw [dite_eq_left hx, dite_eq_left hy, line_reindex b σ x vz.1 hx hy]
  · have hy : ¬φ.Full (vertexPoint (σ.mapElements.obj x) vz.1) := fun h => hx (show φ.Full (σ.mapElements.obj (vertexPoint x vz.1)) from hp.symm ▸ h)
    rw [dite_eq_right hx, dite_eq_right hy]

theorem system_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) (x : Δ.Elements) :
    system fallback (b.reindex σ) x = system fallback b (σ.mapElements.obj x) := by
  ext v w
  change (vertical fallback (b.reindex σ) x v)⁻¹ * _ * vertical fallback (b.reindex σ) x w = _
  rw [vertical_reindex fallback b σ x v, vertical_reindex fallback b σ x w]
  rfl

theorem fillSection_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    fillSection fallback (b.reindex σ) = Term.reindex (fillSection fallback b) (liftSub (interval _) σ) := by
  apply Term.ext
  intro x
  exact congrArg (fun T => T.reindex (fun v => (v, dmVertices x.val.2.down v 0)))
    (system_reindex fallback b σ ((projection (interval Δ)).mapElements.obj x))

end Fill

noncomputable def chosenFilling (fallback : G) (Γ : Context.{u}) : Filling (family G Γ) where
  fill _ _ b := Fill.fillSection fallback b

theorem chosenFilling_lawful (fallback : G) (Γ : Context.{u}) : (chosenFilling fallback Γ).Lawful where
  fills _ _ b := Fill.fillSection_fills fallback b
  uniform _ _ b σ := Fill.fillSection_reindex fallback b σ

noncomputable def filling (Γ : Context.{u}) : Filling (family G Γ) := chosenFilling 1 Γ

theorem filling_lawful (Γ : Context.{u}) : (filling (G := G) Γ).Lawful := chosenFilling_lawful 1 Γ


end GroupNerve
end SquareKit.Cubical.Presheaf

namespace SquareKit.Cubical.Presheaf.GroupNerve
open CategoryTheory
universe u
variable (G : Type u) [Group G]
noncomputable def native (Γ : Context.{u}) : LawfulFamily Γ :=
  ⟨⟨family G Γ, filling Γ⟩, filling_lawful Γ⟩
noncomputable def localFamily (Γ : Context.{u}) : LocalFamily Γ := LocalFamily.ofNative (native G Γ)
noncomputable def code (Γ : Context.{u}) : raisedContext Γ ⟶ smallFamilyCodes.{u} := (localFamily G Γ).code
noncomputable def decodedIso (Γ : Context.{u}) : decode (code G Γ) ≅ family G Γ :=
  (localFamily G Γ).decodeCodeIso

def restrictionIso (Γ : Context.{u}) : Cartesian.restrictFamily (family G Γ) ≅
    Cartesian.GroupNerve.family G (Cartesian.restrict Γ) where
  hom := {
    app := fun _ => 𝟙 _
    naturality := by
      intro x y f
      apply ConcreteCategory.hom_ext
      intro T
      change T.reindex (Cartesian.dmVertices (Cartesian.inclusion.map f.hom.unop)) =
        T.reindex (Cartesian.Cube.vertices f.hom.unop)
      exact congrArg T.reindex (funext (Cartesian.dmVertices_inclusion f.hom.unop)) }
  inv := {
    app := fun _ => 𝟙 _
    naturality := by
      intro x y f
      apply ConcreteCategory.hom_ext
      intro T
      change T.reindex (Cartesian.Cube.vertices f.hom.unop) =
        T.reindex (Cartesian.dmVertices (Cartesian.inclusion.map f.hom.unop))
      exact congrArg T.reindex (funext (Cartesian.dmVertices_inclusion f.hom.unop)).symm }

end SquareKit.Cubical.Presheaf.GroupNerve

namespace SquareKit.Cubical.Cartesian.GroupNerve
open CategoryTheory
universe u
variable (G : Type u) [Group G]
noncomputable def localFamily (Γ : Context.{u}) : LocalFamily Γ :=
  LocalFamily.ofFilling (family G Γ) (filling Γ) (filling_lawful Γ)
noncomputable def code (Γ : Context.{u}) : raisedContext Γ ⟶ smallFamilyCodes.{u} :=
  (localFamily G Γ).code
noncomputable def decodedIso (Γ : Context.{u}) : decode (code G Γ) ≅ family G Γ :=
  (localFamily G Γ).decodeCodeIso
end SquareKit.Cubical.Cartesian.GroupNerve

namespace SquareKit.Cubical.Cartesian.GroupNerve
open CategoryTheory
universe u
variable (G : Type u) [Group G]
theorem zero_subsingleton : Subsingleton (GroupSystem G (Vertex 0)) := by
  constructor
  intro T U
  ext v w
  have h : v = w := Subsingleton.elim _ _
  subst w
  exact (T.identity v).trans (U.identity v).symm

abbrev point : Context.{u} := restrict Presheaf.terminal.{u}

theorem no_constant [Nontrivial G] (S : Type u)
    (e : family G point ≅ constantFamily point S) : False := by
  let x₀ := point.elementsMk (.op (⟨0⟩ : Cube)) PUnit.unit
  let x₁ := point.elementsMk (.op (⟨1⟩ : Cube)) PUnit.unit
  have hs (s t : S) : s = t := by
    have h := (zero_subsingleton G).elim (e.inv.app x₀ s) (e.inv.app x₀ t)
    have hh := congrArg (e.hom.app x₀) h
    exact (e.inv_hom_id_app_apply x₀ s).symm.trans (hh.trans (e.inv_hom_id_app_apply x₀ t))
  obtain ⟨g,h,hgh⟩ := exists_pair_ne G
  let T : GroupSystem G (Vertex 1) := (loop g).reindex (fun v => v 0)
  let U : GroupSystem G (Vertex 1) := (loop h).reindex (fun v => v 0)
  have hh := congrArg (e.inv.app x₁) (hs (e.hom.app x₁ T) (e.hom.app x₁ U))
  have he : T = U := (e.hom_inv_id_app_apply x₁ T).symm.trans (hh.trans (e.hom_inv_id_app_apply x₁ U))
  apply hgh
  simpa only [T, U, GroupSystem.reindex, loop_arrow] using
    congrArg (fun V => V.arrow (fun _ => false) (fun _ => true)) he
end SquareKit.Cubical.Cartesian.GroupNerve

namespace SquareKit.Cubical.Cartesian.GroupSystem
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H] {V : Type w}
def map (f : G →* H) (T : GroupSystem G V) : GroupSystem H V where
  arrow v w := f (T.arrow v w)
  identity v := (congrArg f (T.identity v)).trans f.map_one
  composition v w z := (f.map_mul _ _).symm.trans (congrArg f (T.composition v w z))
end SquareKit.Cubical.Cartesian.GroupSystem
namespace SquareKit.Cubical.Presheaf.GroupNerve
open CategoryTheory
universe u
variable {G : Type u} [Group G]
def autIso (e : G ≃* G) (Γ : Context.{u}) : family G Γ ≅ family G Γ where
  hom := { app := fun _ => TypeCat.ofHom (Cartesian.GroupSystem.map e.toMonoidHom), naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom (Cartesian.GroupSystem.map e.symm.toMonoidHom), naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext x T
    apply Cartesian.GroupSystem.ext
    funext v w
    exact e.symm_apply_apply _
  inv_hom_id := by
    ext x T
    apply Cartesian.GroupSystem.ext
    funext v w
    exact e.apply_symm_apply _
end SquareKit.Cubical.Presheaf.GroupNerve
namespace SquareKit.Cubical.Cartesian.GroupNerve
open CategoryTheory
universe u
variable {G : Type u} [Group G]
def autIso (e : G ≃* G) (Γ : Context.{u}) : family G Γ ≅ family G Γ where
  hom := { app := fun _ => TypeCat.ofHom (GroupSystem.map e.toMonoidHom), naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom (GroupSystem.map e.symm.toMonoidHom), naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext x T
    apply Cartesian.GroupSystem.ext
    funext v w
    exact e.symm_apply_apply _
  inv_hom_id := by
    ext x T
    apply Cartesian.GroupSystem.ext
    funext v w
    exact e.apply_symm_apply _
end SquareKit.Cubical.Cartesian.GroupNerve

namespace SquareKit.Cubical.Presheaf.GroupNerve
open CategoryTheory
universe u
variable (G : Type u) [Group G]

/-- The independently rebuilt chosen filling agrees with substitution. -/
theorem filling_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    (filling (G := G) Γ).reindex σ = filling Δ := rfl

theorem localFamily_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    (localFamily G Γ).reindex σ = localFamily G Δ := rfl

theorem code_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    code G Δ = raisedSub σ ≫ code G Γ :=
  LocalFamily.code_reindex (localFamily G Γ) σ
end SquareKit.Cubical.Presheaf.GroupNerve

namespace SquareKit.Cubical.Cartesian.GroupNerve
open CategoryTheory
universe u
variable (G : Type u) [Group G]

/-- The independently rebuilt chosen filling agrees with substitution. -/
theorem filling_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    (filling (G := G) Γ).reindex σ = filling Δ := rfl

theorem localFamily_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    (localFamily G Γ).reindex σ = localFamily G Δ := rfl

theorem code_reindex {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    code G Δ = raisedSub σ ≫ code G Γ :=
  LocalFamily.code_reindex (localFamily G Γ) σ
end SquareKit.Cubical.Cartesian.GroupNerve
