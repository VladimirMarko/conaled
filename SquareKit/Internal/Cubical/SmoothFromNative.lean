import SquareKit.Internal.Cubical.SmoothToNative

/-! Assemble native far endpoints across smooth stages using the specified
smooth compatibility. Recover the original smooth composition strictly. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W : Ordinary.{u}} {Γ Δ : Context.{u}}

namespace Box
variable {π : A ⟶ W} {P Q : Ordinary.{u}} {L : Line P W} {φ : Extent P}
  (b : Box π L φ)

def stagePath (L : Line P W) (X : Siteᵒᵖ) : total (interval (P.obj X)) ⟶ W.obj X where
  app _ := TypeCat.ofHom fun x => L.val x.1 x.2.down
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := L.natural x.1 x.2.down (𝟙 X) k
    unfold move at e
    rw [W.map_id, P.map_id] at e
    exact e.symm

def stageFace (φ : Extent P) (X : Siteᵒᵖ) : Cofibration (P.obj X) where
  app _ := TypeCat.ofHom fun x => ⟨φ.val x⟩
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := φ.natural x (𝟙 X) k
    unfold move at e
    rw [P.map_id] at e
    exact congrArg ULift.up e.symm

def atStage (b : Box π L φ) (X : Siteᵒᵖ) : OpenBox (Presheaf.reindex (fiberAt π X) (stagePath L X)) (stageFace φ X) where
  base := {
    val x := ⟨atLabel b.cap x.val, congrArg (fun a : P ⟶ W => atLabel a x.val) b.start⟩
    property {x y} m := by
      apply Subtype.ext
      exact ((b.cap.app X).naturality_apply m.hom x.val).symm.trans (congrArg (atLabel b.cap) m.map_val) }
  tube := {
    val x h := ⟨b.tube x.val.1 h x.val.2.down, b.over _ _ _⟩
    property {x y} m h := by
      apply Subtype.ext
      have hx : Face.Full (φ.val (move x.val.1 (𝟙 X) m.hom)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ h
      have e := b.natural x.val.1 h x.val.2.down (𝟙 X) m.hom hx
      have he : (⟨move x.val.1 (𝟙 X) m.hom, ⟨Cube.comp m.hom.unop x.val.2.down⟩⟩ :
          (total (interval (P.obj X))).obj y.obj) = y.val := by
        unfold move
        rw [P.map_id]
        exact m.map_val
      have aux : ∀ (z : (total (interval (P.obj X))).obj y.obj) (hz : Face.Full (φ.val z.1)),
          z = y.val → ∀ hy, b.tube z.1 hz z.2.down = b.tube y.val.1 hy y.val.2.down := by
        intro z hz eq
        subst z
        intros
        rfl
      exact (congrArg ((A.obj X).map m.hom) (StageBox.send_id (b.tube x.val.1 h x.val.2.down)).symm).trans
        (e.trans (aux _ hx he _)) }
  boundary x h := Subtype.ext (b.bottom x.val h)

theorem stage_reindex (σ : Q ⟶ P) (X : Siteᵒᵖ) :
    (b.reindex σ).atStage X = (b.atStage X).reindex (σ.app X) := rfl

theorem stagePath_along (L : Line P W) (f : X ⟶ Y) :
    stagePath L X ≫ W.map f = liftSub (interval (P.obj Y)) (P.map f) ≫ stagePath L Y := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have e := L.natural x.1 x.2.down f (𝟙 I)
  unfold move at e
  rw [(W.obj Y).map_id, (P.obj Y).map_id,
    show Cube.comp (𝟙 I).unop x.2.down = x.2.down from
      @Category.id_comp Cube _ I.unop ⟨1⟩ x.2.down] at e
  exact e

theorem stageFace_along (φ : Extent P) (f : X ⟶ Y) :
    stageFace φ X = (stageFace φ Y).reindex (P.map f) := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have e := φ.natural x f (𝟙 I)
  unfold move at e
  rw [(P.obj Y).map_id] at e
  exact congrArg ULift.up e

theorem tube_along (f : X ⟶ Y) (x : Value P X I) (hx r hy) :
    StageBox.send f (b.tube x hx r) = b.tube ((P.map f).app I x) hy r := by
  have he : move x f (𝟙 I) = (P.map f).app I x := by
    unfold move; rw [(P.obj Y).map_id]; rfl
  have e := b.natural x hx r f (𝟙 I) (by rw [he]; exact hy)
  rw [show Cube.comp (𝟙 I).unop r = r from @Category.id_comp Cube _ I.unop ⟨1⟩ r] at e
  have aux : ∀ z (h : Face.Full (φ.val z)), z = (P.map f).app I x →
      b.tube z h r = b.tube ((P.map f).app I x) hy r := by
    rintro _ _ rfl
    rfl
  refine Eq.trans ?_ (e.trans (aux _ _ he))
  unfold move StageBox.send
  rw [(A.obj Y).map_id]
  rfl
end Box

variable {π : A ⟶ W}

namespace StageFilling
open StageBox
variable (F : StageFilling π) {P Q : Ordinary.{u}} {L : Line P W} {φ : Extent P} (b : Box π L φ)

theorem compare {p q : total (interval Γ) ⟶ W.obj X} {ψ χ : Cofibration Γ}
    (s : OpenBox (reindex (fiberAt π X) p) ψ) (t : OpenBox (reindex (fiberAt π X) q) χ)
    (ep : p = q) (eφ : ψ = χ)
    (cap : ∀ x, (s.base.val x).val = (t.base.val x).val)
    (tube : ∀ x h k, (s.tube.val x h).val = (t.tube.val x k).val)
    (x : (total (interval Γ)).Elements) :
    (((F.op X).fill p ψ s).val x).val = (((F.op X).fill q χ t).val x).val := by
  subst q χ
  have st : s = t := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro y h
      exact Subtype.ext (tube _ _ _)
    · apply Term.ext
      intro y
      exact Subtype.ext (cap _)
  rw [st]

def result (X : Siteᵒᵖ) := (F.op X).fill _ _ (b.atStage X)

theorem result_along (f : X ⟶ Y) (x : (total (interval (P.obj X))).Elements) :
    send f ((F.result b X).val x).val = ((F.result b Y).val
      ((liftSub (interval (P.obj Y)) (P.map f)).mapElements.obj x)).val := by
  have a := F.along _ (b.atStage X) f
  have e := F.compare (q := liftSub (interval (P.obj Y)) (P.map f) ≫ Box.stagePath L Y)
    (extend _ (b.atStage X) f) ((b.atStage Y).reindex (P.map f))
    (Box.stagePath_along L f) (Box.stageFace_along φ f)
    (fun t => (congrArg (fun a : P.obj X ⟶ A.obj Y => a.app t.obj t.val) (b.cap.naturality f)).symm)
    (fun t h k => b.tube_along f t.val.1 h t.val.2.down k) x
  have u := (F.lawful Y).uniform _ _ (b.atStage Y) (P.map f)
  exact (congrArg (fun t => (t.val x).val) a).trans
    (e.trans (congrArg (fun t => (t.val x).val) u))

def finish : P ⟶ A where
  app X := {
    app I := TypeCat.ofHom fun x => ((F.result b X).val
      ((endpointSub (P.obj X) true).mapElements.obj ((P.obj X).elementsMk I x))).val
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro x
      let f : (P.obj X).elementsMk I x ⟶ (P.obj X).elementsMk J ((P.obj X).map k x) :=
        Functor.Elements.homMk k rfl
      exact congrArg Subtype.val ((F.result b X).property
        ((endpointSub (P.obj X) true).mapElements.map f)).symm }
  naturality X Y f := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (F.result_along b f ((endpointSub (P.obj X) true).mapElements.obj
      ((P.obj X).elementsMk I x))).symm

def compose : Composition π where
  comp _ _ b := F.finish b

theorem compose_lawful : F.compose.Lawful where
  over {P} L φ b := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact ((F.result b X).val ((endpointSub _ true).mapElements.obj
      ((P.obj X).elementsMk I x))).property
  full {P} L φ b {X I} x h :=
    congrArg Subtype.val (((F.lawful X).fills _ _ (b.atStage X)).2
      ((endpointSub _ true).mapElements.obj ((P.obj X).elementsMk I x)) h)
  uniform {P Q} L φ b σ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    let t := ((endpointSub (Q.obj X) true).mapElements.obj ((Q.obj X).elementsMk I x))
    exact congrArg (fun a => (a.val t).val)
      ((F.lawful X).uniform _ _ (b.atStage X) (σ.app X)).symm
end StageFilling

namespace StageBox
variable {P : Ordinary.{u}} {L : Line P W} {φ : Extent P} (b : Box π L φ)

def evaluation (X : Siteᵒᵖ) (P : Ordinary.{u}) : parameter X (P.obj X) ⟶ P :=
  transformation (P := parameter X (P.obj X)) (W := P) (fun x => send x.1 x.2) (by
    intro Y Z I J x f k
    rw [send_move, move_pair])

theorem line_evaluation (L : Line P W) (X : Siteᵒᵖ) :
    line (Box.stagePath L X) = L.reindex (evaluation X P) := by
  unfold line Line.reindex
  congr 1
  funext Y I x r
  have e := L.natural x.2 r x.1 (𝟙 I)
  unfold move at e
  rw [(W.obj Y).map_id, (P.obj Y).map_id,
    show Cube.comp (𝟙 I).unop r = r from @Category.id_comp Cube _ I.unop ⟨1⟩ r] at e
  exact e

theorem extent_evaluation (φ : Extent P) (X : Siteᵒᵖ) :
    extent X (Box.stageFace φ X) = φ.reindex (evaluation X P) := by
  unfold extent Extent.reindex
  congr 1
  funext Y I x
  have e := φ.natural x.2 x.1 (𝟙 I)
  unfold move at e
  rw [(P.obj Y).map_id] at e
  exact e

theorem value_evaluation (F : Composition π) (hF : F.Lawful) (X : Siteᵒᵖ) :
    F.fill (box _ (b.atStage X)) = (F.fill b).reindex (evaluation X P) := by
  rw [F.fill_uniform _ hF]
  apply fill_congr _ _ _ (line_evaluation L X) (extent_evaluation φ X)
  · apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun a : P.obj X ⟶ A.obj Y => a.app I x.2) (b.cap.naturality x.1)).symm
  · intro Y I x h k r
    exact b.tube_along x.1 x.2 h r k
end StageBox

/-- Passing to stage fillings and back preserves the entire composition operation. -/
theorem Composition.recover (F : Composition π) (hF : F.Lawful) :
    (F.toStages hF).compose = F := by
  have eq : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P) (b : Box π L φ),
      (F.toStages hF).compose.comp L φ b = F.comp L φ b := by
    intro P L φ b
    rw [← F.fill_finish b hF]
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    let t := ((endpointSub (P.obj X) true).mapElements.obj ((P.obj X).elementsMk I x))
    refine (congrArg (fun d => StageBox.atIdentity d t) (StageBox.value_evaluation b F hF X)).trans ?_
    exact congrArg (fun z => (F.fill b).val z (Cube.endpoint _ true)) (StageBox.send_id x)
  refine congrArg (@Composition.mk _ _ π) ?_
  funext P L φ b
  exact eq _ _ _


namespace StageBox
def insert (X : Siteᵒᵖ) (Γ : Context.{u}) : Γ ⟶ (parameter X Γ).obj X where
  app _ := TypeCat.ofHom fun x => (𝟙 X, x)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Category.comp_id _).symm rfl

theorem stagePath_insert (p : total (interval Γ) ⟶ W.obj X) :
    liftSub (interval ((parameter X Γ).obj X)) (insert X Γ) ≫ Box.stagePath (line p) X = p := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact send_id (p.app I x)
end StageBox

namespace StageFilling
open StageBox
variable (F : StageFilling π) (p : total (interval Γ) ⟶ W.obj X) {φ : Cofibration Γ}
  (b : OpenBox (reindex (fiberAt π X) p) φ)

theorem extend_restrict (x : (total (interval Γ)).Elements) :
    ((F.result (box p b) X).val
      ((liftSub (interval ((parameter X Γ).obj X)) (insert X Γ)).mapElements.obj x)).val =
      (((F.op X).fill p φ b).val x).val := by
  let c := (box p b).atStage X
  have e := (F.lawful X).uniform _ _ c (insert X Γ)
  refine (congrArg (fun a => (a.val x).val) e.symm).trans ?_
  apply F.compare _ b (stagePath_insert p) rfl
  · intro y
    exact send_id (b.base.val y).val
  · intro y h k
    exact send_id (b.tube.val y k).val

theorem recover_comp :
    ((F.compose.toStages F.compose_lawful).op X).comp p φ b =
      (F.op X).comp p φ b := by
  apply Term.ext
  intro x
  apply Subtype.ext
  have e := F.compose.fill_finish (box p b) F.compose_lawful
  exact (congrArg (fun a : parameter X Γ ⟶ A =>
    atLabel a (X := X) (I := x.obj) (𝟙 X, x.val)) e).trans
    (F.extend_restrict p b ((endpointSub Γ true).mapElements.obj x))
end StageFilling

namespace StageFilling
variable {B C : Context.{u}} (q : B ⟶ C)
abbrev delta := constantMode.inverseImage.map q

def constant (F : Filling (fiberAt (delta q) (Opposite.op point))) (hF : F.Lawful) :
    StageFilling (delta q) where
  op _ := F
  lawful _ := hF
  along {_ _ _} p {_} b f := by
    apply Term.ext
    intro x
    rfl

def onTrees (F : StageFilling π) : StageFilling (baseMap π) :=
  (F.compose.onTrees F.compose_lawful).toStages (Composition.onTrees_lawful _ F.compose_lawful)

end StageFilling

end SquareKit.Cubical.SmoothModes
