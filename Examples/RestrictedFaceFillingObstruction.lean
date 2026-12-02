import SquareKit.Internal.Cubical.FaceClassifierFilling
import Examples.RestrictedIntegerComparison

/-! An originally admitted small face family obstructs lawful filling of the restricted universal decoder. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.RestrictedFaceFillingObstruction.FaceExtension
open CategoryTheory SquareKit.Cubical

def cap : (⟨2⟩ : Cartesian.Cube) ⟶ ⟨3⟩ := ![.var 0, .var 0, .var 1]
def tube : (⟨2⟩ : Cartesian.Cube) ⟶ ⟨3⟩ := ![.var 0, .var 1, .var 1]

def capDM : Cube.Hom ⟨2⟩ ⟨3⟩ := Cube.ofRaw ![.var 0, .var 0, .var 1]
def tubeDM : Cube.Hom ⟨2⟩ ⟨3⟩ := Cube.ofRaw ![.var 0, .var 1, .var 1]

theorem cap_inclusion : Cartesian.inclusion.map cap = capDM := by
  apply Quotient.sound
  intro i
  fin_cases i <;> exact .refl _

theorem tube_inclusion : Cartesian.inclusion.map tube = tubeDM := by
  apply Quotient.sound
  intro i
  fin_cases i <;> exact .refl _

theorem no_face_extension (φ : Face.Carrier 3)
    (hcap : Face.substitute capDM φ = Face.atom (1 : Fin 2) true)
    (htube : Face.substitute tubeDM φ = Face.atom (0 : Fin 2) true) : False := by
  have hc := congrArg (fun ψ : Face.Carrier 2 => ψ.holds ![none, some true]) hcap
  have hmap : Face.assignmentMap capDM ![none, some true] =
      ![none, none, some true] := by
    funext i
    fin_cases i <;> rfl
  change φ.holds (Face.assignmentMap capDM ![none, some true]) = true at hc
  rw [hmap] at hc
  have hr : Face.Refines ![none, none, some true] ![some false, some true, some true] := by
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hf := φ.stable _ _ hr hc
  have ht := congrArg (fun ψ : Face.Carrier 2 => ψ.holds ![some false, some true]) htube
  have hmap' : Face.assignmentMap tubeDM ![some false, some true] =
      ![some false, some true, some true] := by
    funext i
    fin_cases i <;> rfl
  change φ.holds (Face.assignmentMap tubeDM ![some false, some true]) = false at ht
  rw [hmap'] at ht
  rw [ht] at hf
  cases hf

end Examples.RestrictedFaceFillingObstruction.FaceExtension

namespace Examples.RestrictedFaceFillingObstruction.Diagonal
open CategoryTheory SquareKit.Cubical Cartesian
universe u
def coordinate (j : Fin 2) : Term (interval (representable.{u} ⟨2⟩)) where
  val x := ⟨fun _ => x.val.down j⟩
  property f := by
    have h := congrArg (fun z => z.down j) f.map_val
    exact congrArg ULift.up (funext (fun _ => h))

def duplicate : (⟨1⟩ : Cartesian.Cube) ⟶ ⟨2⟩ := fun _ => .var 0
abbrev tube : Subcontext (representable.{u} ⟨2⟩) :=
  Subcontext.intervalEq (coordinate 0) (coordinate 1)

def capMap : (⟨2⟩ : Cartesian.Cube) ⟶ Cartesian.Cube.extend ⟨2⟩ :=
  Cartesian.Cube.pair (fun j => .var j) (fun _ => .var 0)

end Examples.RestrictedFaceFillingObstruction.Diagonal

namespace Examples.RestrictedFaceFillingObstruction
open CategoryTheory SquareKit.Cubical
open Cartesian
universe u
abbrev D := Diagonal.coordinate

def family (Γ : Cartesian.Context.{u}) : Cartesian.Family Γ where
  obj x := Presheaf.faceContext.obj (inclusion.op.obj x.obj)
  map f := Presheaf.faceContext.map (inclusion.op.map f.hom)
  map_id x := by
    change Presheaf.faceContext.map (inclusion.op.map (𝟙 x.obj)) = _
    rw [inclusion.op.map_id, Presheaf.faceContext.map_id]
  map_comp f g := by
    change Presheaf.faceContext.map (inclusion.op.map (f.hom ≫ g.hom)) = _
    rw [inclusion.op.map_comp, Presheaf.faceContext.map_comp]

def atomTerm {Γ : Cartesian.Context.{u}} (r : Cartesian.Term (Cartesian.interval Γ)) :
    Cartesian.Term (family Γ) where
  val x := ⟨SquareKit.Cubical.Face.endpoint (inclusion.map (r.val x).down) true⟩
  property {x y} f := by
    apply congrArg ULift.up
    change SquareKit.Cubical.Face.substitute (inclusion.map f.hom.unop)
      (SquareKit.Cubical.Face.endpoint (inclusion.map (r.val x).down) true) = _
    apply (SquareKit.Cubical.Face.endpoint_substitute (inclusion.map f.hom.unop) (inclusion.map (r.val x).down) true).trans
    apply congrArg (fun k => SquareKit.Cubical.Face.endpoint k true)
    have h := congrArg ULift.down (r.property f)
    change f.hom.unop ≫ (r.val x).down = (r.val y).down at h
    exact (inclusion.map_comp f.hom.unop (r.val x).down).symm.trans (congrArg inclusion.map h)

theorem diagonal_formula :
    (Cartesian.Face.cofibration (Cartesian.Face.eq (.var (0 : Fin 2)) (.var 1))).toSubcontext =
      Diagonal.tube.{u} := by
  apply Cartesian.Subcontext.ext
  intro x
  constructor
  · intro h
    change x.val.down 0 = x.val.down 1 at h
    exact congrArg (fun d => ULift.up (fun _ : Fin 1 => d)) h
  · intro h
    exact congrArg (fun r => r.down 0) h

def box : Cartesian.OpenBox (family (Cartesian.total (Cartesian.interval (Cartesian.representable.{u} ⟨2⟩))))
    Diagonal.tube (D 0) where
  base := atomTerm (D 1)
  tube := {
    val := fun x _ => (atomTerm (Cartesian.generic (Cartesian.interval (Cartesian.representable ⟨2⟩)))).val x
    natural := fun f _ => (atomTerm (Cartesian.generic (Cartesian.interval (Cartesian.representable ⟨2⟩)))).property f }
  boundary x hx := by
    change (atomTerm (D 0)).val x = (atomTerm (D 1)).val x
    exact congrArg (fun r => ULift.up (SquareKit.Cubical.Face.endpoint (inclusion.map r.down) true)) hx

theorem no_fill (c : Cartesian.Term (family (Cartesian.total (Cartesian.interval (Cartesian.representable.{u} ⟨2⟩)))))
    (hc : box.Fills c) : False := by
  let s := Cartesian.Term.reindex c (Cartesian.representableIntervalIso ⟨2⟩).inv
  let x := Cartesian.representableGeneric.{u} (⟨3⟩ : Cartesian.Cube)
  let φ := (s.val x).down
  apply FaceExtension.no_face_extension φ
  · have hn := s.property (Cartesian.representableGenericHom FaceExtension.cap)
    have hb := congrArg (fun t => t.val (Cartesian.representableGeneric.{u} (⟨2⟩ : Cartesian.Cube))) hc.1
    change (⟨SquareKit.Cubical.Face.substitute (inclusion.map FaceExtension.cap) φ⟩ : ULift _) = _ at hn
    have hm : FaceExtension.cap = Diagonal.capMap := by
      funext i
      fin_cases i <;> rfl
    have hv : s.val ((Cartesian.representableMap FaceExtension.cap).mapElements.obj (Cartesian.representableGeneric.{u} (⟨2⟩ : Cartesian.Cube))) =
        c.val ((Cartesian.graph (D 0)).mapElements.obj (Cartesian.representableGeneric.{u} (⟨2⟩ : Cartesian.Cube))) := by
      rw [hm]
      rfl
    have hb := hv.trans hb
    have he := congrArg ULift.down (hn.trans hb)
    rw [FaceExtension.cap_inclusion] at he
    exact he
  · have hn := s.property (Cartesian.representableGenericHom FaceExtension.tube)
    let y := (Cartesian.representableIntervalIso ⟨2⟩).inv.mapElements.obj
      ((Cartesian.representableMap FaceExtension.tube).mapElements.obj
        (Cartesian.representableGeneric.{u} (⟨2⟩ : Cartesian.Cube)))
    have ht := hc.2 y rfl
    change (⟨SquareKit.Cubical.Face.substitute (inclusion.map FaceExtension.tube) φ⟩ : ULift _) = _ at hn
    have he := congrArg ULift.down (hn.trans ht)
    rw [FaceExtension.tube_inclusion] at he
    exact he

abbrev base : Cartesian.Context.{1} := Cartesian.restrict (Presheaf.raisedContext Presheaf.terminal.{0})

def baseSub (Γ : Cartesian.Context.{1}) : Γ ⟶ base where
  app _ := TypeCat.ofHom (fun _ => ⟨PUnit.unit⟩)
  naturality _ _ _ := rfl

theorem no_family_lawful (F : Cartesian.Filling (family base)) : ¬ F.Lawful := by
  intro hF
  exact no_fill (F.fill (baseSub _) Diagonal.tube (D 0) box)
    (hF.fills (baseSub _) Diagonal.tube (D 0) box)

def raisedFamilyIso :
    Cartesian.restrictFamily (Presheaf.Raising.family (Presheaf.FaceClassifier.family Presheaf.terminal.{0})) ≅ family base where
  hom := { app := fun _ => TypeCat.ofHom (fun z => ⟨z.down.down⟩), naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom (fun z => ⟨⟨z.down⟩⟩), naturality := fun _ _ _ => rfl }

noncomputable def restrictedCode := Cartesian.restrictMap (Presheaf.FaceClassifier.code Presheaf.terminal.{0})

noncomputable def classifiedIso :
    Cartesian.reindex Examples.RestrictedIntegerComparison.universal restrictedCode ≅ family base :=
  Functor.isoWhiskerLeft (Cartesian.elements _)
    (Presheaf.Raising.iso (Presheaf.FaceClassifier.decodedIso Presheaf.terminal.{0})) ≪≫ raisedFamilyIso

theorem no_universal_lawful (F : Cartesian.Filling Examples.RestrictedIntegerComparison.universal) :
    ¬ F.Lawful := by
  intro hF
  exact no_family_lawful ((F.reindex restrictedCode).transport classifiedIso)
    (Cartesian.Filling.transport_lawful _ _ (hF.reindex restrictedCode))

end Examples.RestrictedFaceFillingObstruction
