import Applications.Orbifolds.VerticalFamilies

/-! Smooth algebra diagrams for tangent structure, before application of a space. -/
noncomputable section
namespace Orbifolds.TangentStages
open CategoryTheory SquareKit SmoothAlgebra SmoothOpenArcs MixedTransport ProbeTangent VerticalFamilies
attribute [local instance] DualExtension.smoothStructure planeStructure

abbrev Alg := SmoothStage.SmoothObject
instance : Category Alg where
  Hom A B := Hom A.Carrier B.Carrier
  id _ := Hom.ident
  comp f g := Hom.comp g f
  id_comp _ := Hom.comp_ident _
  comp_id _ := Hom.ident_comp _
  assoc _ _ _ := (Hom.comp_assoc _ _ _).symm

abbrev hom {A B : Alg} (f : A ⟶ B) : Hom A.Carrier B.Carrier := f

abbrev D : Alg ⥤ Alg where
  obj A := ⟨DualNumber A.Carrier⟩
  map f := dual (hom f)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev W (n : ℕ) : Alg ⥤ Alg where
  obj A := ⟨Plane A.Carrier n⟩
  map f := planeChange (hom f)
  map_id _ := rfl
  map_comp _ _ := rfl

def p : D ⟶ 𝟭 Alg where
  app _ := residue
  naturality _ _ _ := rfl

def e : 𝟭 Alg ⟶ D where
  app _ := DualExtension.inclusion
  naturality _ _ f := Hom.ext fun _ => TrivSqZeroExt.ext rfl
    (map_zero (hom f).toAlgHom).symm

def l : D ⟶ D ⋙ D where
  app _ := vertical
  naturality _ _ f := Hom.ext fun z => (natural_lift (hom f) z).symm

def c : D ⋙ D ⟶ D ⋙ D where
  app _ := flip
  naturality _ _ f := Hom.ext fun z => (natural_flip (hom f) z).symm

def col {n : ℕ} (i : Fin n) : W n ⟶ D where
  app _ := ⟨fun x => ⟨x.fst,x.snd i⟩,fun _ _ => rfl⟩
  naturality _ _ _ := rfl

def point (n : ℕ) : W n ⟶ 𝟭 Alg where
  app _ := ⟨fun x => x.fst,fun _ _ => rfl⟩
  naturality _ _ _ := rfl

def m : W 2 ⟶ D where
  app _ := sumAxes
  naturality _ _ f := Hom.ext fun _ => TrivSqZeroExt.ext rfl ((hom f).map_add _ _).symm


variable {A B : Alg} {n : ℕ}

/-- Assemble a fan of arcs with a specified common point. -/
def fan (x : A ⟶ B) (u : Fin n → (A ⟶ D.obj B))
    (h : ∀ i, u i ≫ p.app B = x) : A ⟶ (W n).obj B :=
  ((VerticalFamilies.fiberPower (hom x) n).symm (fun i => ⟨hom (u i),h i⟩)).val

theorem fan_col (x : A ⟶ B) (u : Fin n → (A ⟶ D.obj B))
    (h : ∀ i, u i ≫ p.app B = x) (i : Fin n) :
    fan x u h ≫ (col i).app B = u i := by
  apply Hom.ext
  intro z
  exact TrivSqZeroExt.ext (congrArg (fun k => hom k z) (h i)).symm rfl

def both (u v : A ⟶ D.obj B) (h : u ≫ p.app B = v ≫ p.app B) : A ⟶ (W 2).obj B :=
  fan (u ≫ p.app B) ![u,v] (by intro i; fin_cases i; exact rfl; exact h.symm)

variable (R : Alg)

theorem unit : both (𝟙 (D.obj R)) (p.app R ≫ e.app R) rfl ≫ m.app R = 𝟙 _ :=
  Hom.ext fun _ => TrivSqZeroExt.ext rfl (add_zero _)

theorem comm :
    both ((col 1).app R) ((col 0).app R) rfl ≫ m.app R = m.app R :=
  Hom.ext fun _ => TrivSqZeroExt.ext rfl (add_comm _ _)

abbrev axis (i : Fin 3) := (col i).app R

theorem assoc :
    both (both (axis R 0) (axis R 1) rfl ≫ m.app R) (axis R 2) rfl ≫ m.app R =
    both (axis R 0) (both (axis R 1) (axis R 2) rfl ≫ m.app R) rfl ≫ m.app R :=
  Hom.ext fun _ => TrivSqZeroExt.ext rfl (add_assoc _ _ _)

theorem lift_p : l.app R ≫ p.app (D.obj R) = p.app R ≫ e.app R := by
  apply Hom.ext
  intro z
  change (vertical z).fst = _
  rw [vertical_apply]
  rfl

theorem lift_e : e.app R ≫ l.app R = e.app R ≫ e.app (D.obj R) := by
  apply Hom.ext
  intro z
  change vertical (DualExtension.inclusion z) = _
  rw [vertical_apply]
  rfl

def lifts : (W 2).obj R ⟶ (W 2).obj (D.obj R) :=
  both ((col 0).app R ≫ l.app R) ((col 1).app R ≫ l.app R)
    (by rw [Category.assoc,Category.assoc,lift_p];rfl)

theorem lift_m : lifts R ≫ m.app (D.obj R) = m.app R ≫ l.app R := by
  apply Hom.ext
  intro z
  change (⟨(vertical (R := R.Carrier) ⟨z.fst,z.snd 0⟩).fst,
    (vertical (R := R.Carrier) ⟨z.fst,z.snd 0⟩).snd +
    (vertical (R := R.Carrier) ⟨z.fst,z.snd 1⟩).snd⟩ : DualNumber (DualNumber R.Carrier)) =
    vertical (sumAxes z)
  erw [vertical_apply,vertical_apply,vertical_apply]
  exact TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext (zero_add _) rfl)


theorem flip_p : c.app R ≫ D.map (p.app R) = p.app (D.obj R) :=
  Hom.ext fun z => congrArg (fun x => dual residue x) (flip_apply z)

theorem flip_e : e.app (D.obj R) ≫ c.app R = D.map (e.app R) :=
  Hom.ext fun z => flip_apply (DualExtension.inclusion z)

private def transposeAxes (z : Plane (DualNumber R.Carrier) 2) :
    DualNumber (Plane R.Carrier 2) :=
  ⟨⟨z.fst.fst,fun i => (z.snd i).fst⟩,⟨z.fst.snd,fun i => (z.snd i).snd⟩⟩

private theorem detect {x y : DualNumber (Plane R.Carrier 2)}
    (h : ∀ i : Fin 2, dual (hom ((col i).app R)) x = dual (hom ((col i).app R)) y) :
    x = y :=
  TrivSqZeroExt.ext
    (TrivSqZeroExt.ext (congrArg (fun t => t.fst.fst) (h 0))
      (funext fun i => congrArg (fun t => t.fst.snd) (h i)))
    (TrivSqZeroExt.ext (congrArg (fun t => t.snd.fst) (h 0))
      (funext fun i => congrArg (fun t => t.snd.snd) (h i)))

private theorem transposed (i : Fin 2) (z : Plane (DualNumber R.Carrier) 2) :
    dual (hom ((col i).app R)) (transposeAxes R z) =
      flip (hom ((col i).app (D.obj R)) z) :=
  (flip_apply (hom ((col i).app (D.obj R)) z)).symm

def interchange : (W 2).obj (D.obj R) ⟶ D.obj ((W 2).obj R) :=
  ⟨transposeAxes R,by
    intro n f z
    apply detect
    intro i
    rw [transposed,(dual (hom ((col i).app R))).map_act,
      (hom ((col i).app (D.obj R))).map_act,flip.map_act]
    exact congrArg (act f) (funext fun j => (transposed R i (z j)).symm)⟩

theorem interchange_col (i : Fin 2) :
    interchange R ≫ D.map ((col i).app R) = (col i).app (D.obj R) ≫ c.app R :=
  Hom.ext (transposed R i)

theorem flip_m : m.app (D.obj R) ≫ c.app R = interchange R ≫ D.map (m.app R) :=
  Hom.ext fun z => flip_apply (sumAxes z)

theorem flip_flip : c.app R ≫ c.app R = 𝟙 _ := Hom.ext involution
theorem fixed_lift : l.app R ≫ c.app R = l.app R := Hom.ext fixed
theorem coassoc : l.app R ≫ l.app (D.obj R) = l.app R ≫ D.map (l.app R) :=
  Hom.ext lift_twice
set_option maxHeartbeats 600000 in
theorem yang_baxter :
    c.app (D.obj R) ≫ D.map (c.app R) ≫ c.app (D.obj R) =
    D.map (c.app R) ≫ c.app (D.obj R) ≫ D.map (c.app R) := by apply Hom.ext; intro z; exact braid (R := R.Carrier) z
theorem exchange_lift :
    D.map (l.app R) ≫ c.app (D.obj R) ≫ D.map (c.app R) =
    c.app R ≫ l.app (D.obj R) := Hom.ext exchange


def verticalPair : (W 2).obj R ⟶ (W 2).obj (D.obj R) :=
  both ((col 0).app R ≫ l.app R) ((col 1).app R ≫ D.map (e.app R))
    (by rw [Category.assoc,Category.assoc,lift_p];rfl)

def w := verticalPair R ≫ m.app (D.obj R)

theorem w_apply (z : Plane R.Carrier 2) :
    hom (w R) z = (⟨⟨z.fst,0⟩,⟨z.snd 1,z.snd 0⟩⟩ : DualNumber (DualNumber R.Carrier)) := by
  change (⟨(vertical (R := R.Carrier) ⟨z.fst,z.snd 0⟩).fst,
    (vertical (R := R.Carrier) ⟨z.fst,z.snd 0⟩).snd +
    (DualExtension.inclusion (z.snd 1))⟩ : DualNumber (DualNumber R.Carrier)) = _
  erw [vertical_apply]
  exact TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext (zero_add _) (add_zero _))

def constant := D.map (p.app R) ≫ p.app R ≫ e.app R

theorem equalizes : w R ≫ p.app (D.obj R) = w R ≫ constant R := by
  apply Hom.ext
  intro z
  change (hom (w R) z).fst = (⟨(hom (w R) z).fst.fst,0⟩ : DualNumber R.Carrier)
  rw [w_apply];rfl

end Orbifolds.TangentStages
