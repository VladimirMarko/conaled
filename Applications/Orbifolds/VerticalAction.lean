import Applications.Orbifolds.TangentStages
import Applications.Orbifolds.SourceLifts
import Applications.Orbifolds.CircleCharts

/-! Tangent pairs and the normalized vertical lift for the circle over a smooth stage. -/
noncomputable section
namespace Orbifolds.VerticalAction
open CategoryTheory Limits OrbitAtlas FormalCircle SourceLifts

variable (R : Type) [CommRing R]

def project : Map (lifted R) (ordinary R) :=
  ⟨MonoidHom.fst _ _,Prod.fst,fun _ _ => rfl⟩

theorem lifts : Function.Surjective (project R).labels :=
  fun g => ⟨(g,1),rfl⟩

abbrev Labels := Rot R × Multiplicative R × Multiplicative R
abbrev Pairs := Vec R × Vec R × Vec R

def pairs : Action (Labels R) (Pairs R) where
  act g p := (act g.1 p.1,velocity g.1 g.2.1.toAdd p.1 p.2.1,velocity g.1 g.2.2.toAdd p.1 p.2.2)
  unit p := by
    change (act (unit _) p.1,velocity (unit _) 0 p.1 p.2.1,velocity (unit _) 0 p.1 p.2.2) = p
    simp [velocity,unit_act]
  mul g h p := by
    have eq (a b : Multiplicative R) (v : Vec R) := congrArg Prod.snd
      ((lifted R).mul (g.1,a) (h.1,b) (p.1,v))
    exact Prod.ext (mul_act _ _ _) (Prod.ext (eq g.2.1 h.2.1 p.2.1) (eq g.2.2 h.2.2 p.2.2))

def left : Map (pairs R) (lifted R) :=
  ⟨⟨⟨fun g => (g.1,g.2.1),rfl⟩,fun _ _ => rfl⟩,fun p => (p.1,p.2.1),fun _ _ => rfl⟩

def right : Map (pairs R) (lifted R) :=
  ⟨⟨⟨fun g => (g.1,g.2.2),rfl⟩,fun _ _ => rfl⟩,fun p => (p.1,p.2.2),fun _ _ => rfl⟩

private theorem match_two {X Y : Type} (p q : X × Y) (h : p.1 = q.1) :
    ∃! z : X × Y × Y, (z.1,z.2.1) = p ∧ (z.1,z.2.2) = q := by
  refine ⟨(p.1,p.2,q.2),⟨rfl,Prod.ext h rfl⟩,?_⟩
  rintro ⟨a,b,c⟩ ⟨rfl,rfl⟩
  rfl

theorem pair_square : Matching (project R) (project R) (left R) (right R) where
  points _ := rfl
  labels _ := rfl
  matchPoint := match_two
  matchLabel := match_two

def constants : R →+* DualNumber R := TrivSqZeroExt.inlHom R R

def zero : Map (ordinary R) (ordinary (DualNumber R)) where
  labels := {
    toFun := FormalCircle.map (constants R)
    map_one' := map_unit _
    map_mul' := FormalCircle.map_mul _ }
  points := push (constants R)
  target := map_act _

def residue : Map (ordinary (DualNumber R)) (ordinary R) where
  labels := {
    toFun := FormalCircle.map (TrivSqZeroExt.fstHom R R R)
    map_one' := map_unit _
    map_mul' := FormalCircle.map_mul _ }
  points := fun p => (p.1.fst,p.2.fst)
  target _ _ := rfl

def splitZero : (zero R).toFunctor ⋙ (residue R).toFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => Iso.refl x) fun f => by
    apply SourceLifts.Arrow.ext
    change 1*f.label = f.label*1
    simp

def base : Map (pairs R) (ordinary R) :=
  ⟨MonoidHom.fst _ _,Prod.fst,fun _ _ => rfl⟩

private def pack (a b : R) : DualNumber R := ⟨a,b⟩

private theorem component (x z a b c e : R) :
    pack R (x*(a-c*z)) (x*(b-e*z)) =
      pack R x 0 * (pack R a b - pack R c e * pack R z 0) := by
  apply TrivSqZeroExt.ext
  · rfl
  · simp only [TrivSqZeroExt.snd_sub,DualNumber.snd_mul]
    dsimp [pack]
    ring

def mix : Map (pairs R) (lifted (DualNumber R)) where
  labels := {
    toFun g := ((zero R).labels g.1, Multiplicative.ofAdd
      (⟨g.2.1.toAdd,g.2.2.toAdd⟩ : DualNumber R))
    map_one' := Prod.ext (zero R).labels.map_one rfl
    map_mul' g h := Prod.ext ((zero R).labels.map_mul _ _) rfl }
  points p := ((zero R).points p.1,(unpack R).symm p.2)
  target g p := by
    refine Prod.ext ((zero R).target _ _) ?_
    change (unpack R).symm (velocity g.1 g.2.1.toAdd p.1 p.2.1,
      velocity g.1 g.2.2.toAdd p.1 p.2.2) =
      velocity (FormalCircle.map (constants R) g.1) (⟨g.2.1.toAdd,g.2.2.toAdd⟩ : DualNumber R)
        (push (constants R) p.1) ((unpack R).symm p.2)
    have aux (x z a b c e : R) :
        pack R (x*(a+c*z)) (x*(b+e*z)) =
          pack R x 0 * (pack R a b + pack R c e * pack R z 0) := by
      apply TrivSqZeroExt.ext
      · rfl
      · simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul]
        dsimp [pack]
        ring
    apply Prod.ext
    · exact congrArg₂ (· - ·) (component R g.1.x p.1.2 p.2.1.1 p.2.2.1 g.2.1.toAdd g.2.2.toAdd)
        (aux g.1.y p.1.1 p.2.1.2 p.2.2.2 g.2.1.toAdd g.2.2.toAdd)
    · exact congrArg₂ (· + ·) (component R g.1.y p.1.2 p.2.1.1 p.2.2.1 g.2.1.toAdd g.2.2.toAdd)
        (aux g.1.x p.1.1 p.2.1.2 p.2.2.2 g.2.1.toAdd g.2.2.toAdd)

theorem vertical_square : Matching (project (DualNumber R)) (zero R) (mix R) (base R) where
  points _ := rfl
  labels _ := rfl
  matchPoint p z h := by
    change p.1 = (zero R).points z at h
    refine ⟨(z,unpack R p.2),⟨Prod.ext h.symm ((unpack R).symm_apply_apply _),rfl⟩,?_⟩
    intro w hw
    exact Prod.ext hw.2 (by rw [← hw.1]; rfl)
  matchLabel g u h := by
    change g.1 = (zero R).labels u at h
    refine ⟨(u,Multiplicative.ofAdd g.2.toAdd.fst,Multiplicative.ofAdd g.2.toAdd.snd),
      ⟨Prod.ext h.symm rfl,rfl⟩,?_⟩
    intro w hw
    rw [← hw.1,← hw.2]
    rfl

abbrev PairTarget := CategoricalPullback (project R).toFunctor (project R).toFunctor

abbrev NormalTarget := VerticalStack.Vertical (project (DualNumber R)).toFunctor (splitZero R)

def vertical : PairTarget R ≌ NormalTarget R :=
  ((pair_square R).comparison (lifts R)).symm.trans
    (((vertical_square R).comparison (lifts (DualNumber R))).trans
      (VerticalStack.comparison _ (splitZero R)).symm)

def add : Map (pairs R) (lifted R) where
  labels := {
    toFun g := (g.1,g.2.1*g.2.2)
    map_one' := Prod.ext rfl (one_mul _)
    map_mul' g h := Prod.ext rfl (mul_mul_mul_comm _ _ _ _) }
  points p := (p.1,p.2.1+p.2.2)
  target g p := by
    refine Prod.ext rfl ?_
    change velocity g.1 g.2.1.toAdd p.1 p.2.1 + velocity g.1 g.2.2.toAdd p.1 p.2.2 =
      velocity g.1 (g.2.1.toAdd+g.2.2.toAdd) p.1 (p.2.1+p.2.2)
    ext <;> simp [velocity,act] <;> ring

def sum : PairTarget R ⥤ SourceLifts.Point (lifted R) :=
  ((pair_square R).comparison (lifts R)).inverse ⋙ (add R).toFunctor

def sumOnPairs : (pair_square R).compare ⋙ sum R ≅ (add R).toFunctor :=
  Functor.isoWhiskerRight ((pair_square R).comparison (lifts R)).unitIso.symm (add R).toFunctor


/-- Compare the descended vertical equivalence on strict representatives.
The last functor puts back the normalized comparison arrow. -/
def verticalOnPairs :
    (pair_square R).compare ⋙ (vertical R).functor ⋙
      VerticalStack.compare _ (splitZero R) ≅ (vertical_square R).compare := by
  let a := (pair_square R).comparison (lifts R)
  let b := (vertical_square R).comparison (lifts (DualNumber R))
  let c := VerticalStack.comparison (project (DualNumber R)).toFunctor (splitZero R)
  exact (Functor.isoWhiskerRight a.unitIso.symm (b.functor ⋙ c.inverse ⋙ c.functor)) ≪≫
    Functor.isoWhiskerLeft b.functor c.counitIso

variable {R} {S : Type} [CommRing S]

def changePairs (f : R →+* S) : Map (pairs R) (pairs S) where
  labels := {
    toFun g := (FormalCircle.map f g.1,Multiplicative.ofAdd (f g.2.1.toAdd),
      Multiplicative.ofAdd (f g.2.2.toAdd))
    map_one' := Prod.ext (map_unit f) (Prod.ext
      (congrArg Multiplicative.ofAdd f.map_zero) (congrArg Multiplicative.ofAdd f.map_zero))
    map_mul' g h := Prod.ext (FormalCircle.map_mul _ _ _) (Prod.ext
      (congrArg Multiplicative.ofAdd (f.map_add _ _)) (congrArg Multiplicative.ofAdd (f.map_add _ _))) }
  points p := (push f p.1,push f p.2.1,push f p.2.2)
  target g p := by
    have e (a : R) (v : Vec R) :
        push f (velocity g.1 a p.1 v) =
          velocity (FormalCircle.map f g.1) (f a) (push f p.1) (push f v) := by
      rw [velocity,map_act,velocity]
      simp [push]
    exact Prod.ext (map_act _ _ _) (Prod.ext (e g.2.1.toAdd _) (e g.2.2.toAdd _))

theorem sum_change (f : R →+* S) (g : Labels R) (z : Pairs R) :
    (add S).points ((changePairs f).points z) =
      (push f ((add R).points z).1,push f ((add R).points z).2) ∧
    (add S).labels ((changePairs f).labels g) =
      (FormalCircle.map f g.1,Multiplicative.ofAdd (f ((add R).labels g).2.toAdd)) := by
  refine ⟨Prod.ext rfl (Prod.ext (f.map_add _ _).symm (f.map_add _ _).symm),
    Prod.ext rfl (congrArg Multiplicative.ofAdd (f.map_add _ _).symm)⟩

open SquareKit SmoothAlgebra TangentStages VerticalFamilies
attribute [local instance] DualExtension.smoothStructure planeStructure

variable (A : Alg)

/-- The first input of w is the mixed slope. -/
def axes (x b d : A.Carrier) : Plane A.Carrier 2 := ⟨x,![d,b]⟩

theorem mixed (x b d : A.Carrier) :
    hom (w A) (axes A x b d) =
      (⟨⟨x,0⟩,⟨b,d⟩⟩ : DualNumber (DualNumber A.Carrier)) :=
  w_apply _ _

theorem interchange (x b d : A.Carrier) :
    ProbeTangent.flip (hom (w A) (axes A x b d)) =
      (⟨⟨x,b⟩,⟨0,d⟩⟩ : DualNumber (DualNumber A.Carrier)) := by
  rw [ProbeTangent.flip_apply,mixed]
  rfl

theorem mixed_point (p : Pairs A.Carrier) :
    (FormalCircle.unpack _).symm ((mix A.Carrier).points p) =
      (hom (w A) (axes A p.1.1 p.2.1.1 p.2.2.1),
       hom (w A) (axes A p.1.2 p.2.1.2 p.2.2.2)) := by
  rw [mixed,mixed]
  rfl

theorem mixed_label (g : Labels A.Carrier) :
    let h := (mix A.Carrier).labels g
    let r := spin h.1 h.2.toAdd
    (r.x,r.y) =
      (hom (w A) (axes A g.1.x (-g.2.1.toAdd*g.1.y) (-g.2.2.toAdd*g.1.y)),
       hom (w A) (axes A g.1.y (g.2.1.toAdd*g.1.x) (g.2.2.toAdd*g.1.x))) := by
  have times (b d x : A.Carrier) :
      pack _ b d * pack _ x 0 = pack _ (b*x) (d*x) := by
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul]
      dsimp [pack]
      ring
  rw [mixed,mixed]
  exact Prod.ext (congrArg (pack _ (pack _ g.1.x 0))
    (times (-g.2.1.toAdd) (-g.2.2.toAdd) g.1.y))
    (congrArg (pack _ (pack _ g.1.y 0)) (times g.2.1.toAdd g.2.2.toAdd g.1.x))


section Powers
variable (R : Type) [CommRing R] (I : Type)

def family : Action (Rot R × (I → Multiplicative R)) (Vec R × (I → Vec R)) where
  act g z := (act g.1 z.1,fun i => velocity g.1 (g.2 i).toAdd z.1 (z.2 i))
  unit z := by
    refine Prod.ext (unit_act _) (funext fun i => ?_)
    exact congrArg Prod.snd ((lifted R).unit (z.1,z.2 i))
  mul g h z := by
    refine Prod.ext (mul_act _ _ _) (funext fun i => ?_)
    exact congrArg Prod.snd ((lifted R).mul (g.1,g.2 i) (h.1,h.2 i) (z.1,z.2 i))

def forget : Map (family R I) (ordinary R) :=
  ⟨MonoidHom.fst _ _,Prod.fst,fun _ _ => rfl⟩

def head : Map (family R (Option I)) (lifted R) :=
  ⟨⟨⟨fun g => (g.1,g.2 none),rfl⟩,fun _ _ => rfl⟩,fun p => (p.1,p.2 none),fun _ _ => rfl⟩

def tail : Map (family R (Option I)) (family R I) :=
  ⟨⟨⟨fun g => (g.1,g.2 ∘ some),rfl⟩,fun _ _ => rfl⟩,fun p => (p.1,p.2 ∘ some),fun _ _ => rfl⟩

private theorem match_family {X Y : Type} (p : X × Y) (q : X × (I → Y)) (h : p.1 = q.1) :
    ∃! z : X × (Option I → Y), (z.1,z.2 none) = p ∧ (z.1,z.2 ∘ some) = q := by
  refine ⟨(p.1,fun i => i.elim p.2 q.2),⟨rfl,Prod.ext h rfl⟩,?_⟩
  rintro ⟨x,f⟩ ⟨rfl,rfl⟩
  exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

theorem power_square :
    Matching (project R) (forget R I) (head R I) (tail R I) where
  points _ := rfl
  labels _ := rfl
  matchPoint := match_family I
  matchLabel := match_family I

def successor : SourceLifts.Point (family R (Option I)) ≌
    CategoricalPullback (project R).toFunctor (forget R I).toFunctor :=
  (power_square R I).comparison (lifts R)

end Powers



theorem mix_change (B : Alg) (f : A ⟶ B) (g : Labels A.Carrier) (z : Pairs A.Carrier) :
    let k := (hom f).toAlgHom.toRingHom
    let h := (MixedTransport.dual (hom f)).toAlgHom.toRingHom
    let j := (mix A.Carrier).labels g
    let p := (mix A.Carrier).points z
    (mix B.Carrier).points ((changePairs k).points z) =
      (push h p.1,push h p.2) ∧
    (mix B.Carrier).labels ((changePairs k).labels g) =
      (FormalCircle.map h j.1,Multiplicative.ofAdd (h j.2.toAdd)) := by
  have e (x : A.Carrier) :
      (MixedTransport.dual (hom f)) (constants A.Carrier x) =
        constants B.Carrier (hom f x) :=
    TrivSqZeroExt.ext rfl (hom f).toAlgHom.map_zero
  exact ⟨Prod.ext (Prod.ext (e _).symm (e _).symm) rfl,
    Prod.ext (Rot.ext (e _).symm (e _).symm) rfl⟩


def changeOne (f : R →+* S) : Map (lifted R) (lifted S) where
  labels := {
    toFun g := (FormalCircle.map f g.1,Multiplicative.ofAdd (f g.2.toAdd))
    map_one' := Prod.ext (map_unit _) (congrArg Multiplicative.ofAdd f.map_zero)
    map_mul' g h := Prod.ext (FormalCircle.map_mul _ _ _) (congrArg Multiplicative.ofAdd (f.map_add _ _)) }
  points p := (push f p.1,push f p.2)
  target g p := by
    refine Prod.ext (map_act _ _ _) ?_
    change push f (velocity g.1 g.2.toAdd p.1 p.2) = velocity _ _ _ _
    rw [velocity,map_act,velocity]
    simp [push]

def changeWeak (f : R →+* S) : PairTarget R ⥤ PairTarget S :=
  ((pair_square R).comparison (lifts R)).inverse ⋙ (changePairs f).toFunctor ⋙
    (pair_square S).compare

def sumSquare (f : R →+* S) :
    (changePairs f).toFunctor ⋙ (add S).toFunctor ≅ (add R).toFunctor ⋙ (changeOne f).toFunctor :=
  NatIso.ofComponents (fun x => eqToIso (SourceLifts.Point.ext (sum_change f 1 x.val).1))
    (by
      intro x y g
      have aux {p q : SourceLifts.Point (lifted S)} (e : p = q) :
          (eqToHom e).label = 1 := by subst q; rfl
      apply SourceLifts.Arrow.ext
      have step (p : Pairs R) : SourceLifts.Point.mk (a := lifted S) ((add S).points ((changePairs f).points p)) =
          ⟨(changeOne f).points ((add R).points p)⟩ := SourceLifts.Point.ext (sum_change f 1 p).1
      change (eqToHom (step y.val)).label * (add S).labels ((changePairs f).labels g.label) =
        (changeOne f).labels ((add R).labels g.label) * (eqToHom (step x.val)).label
      rw [aux,aux,one_mul,mul_one]
      exact (sum_change f g.label x.val).2)

def sumNatural (f : R →+* S) :
    changeWeak f ⋙ sum S ≅ sum R ⋙ (changeOne f).toFunctor :=
  Functor.isoWhiskerLeft ((pair_square R).comparison (lifts R)).inverse
    (Functor.isoWhiskerLeft (changePairs f).toFunctor (sumOnPairs S) ≪≫ sumSquare f)

/-- A change of presentation on weak pairs is determined by what it does
on strict pairs. In particular it need not use the chosen quasi-inverse. -/
def changeWeakIso (f : R →+* S) (U : PairTarget R ⥤ PairTarget S)
    (i : (pair_square R).compare ⋙ U ≅ (changePairs f).toFunctor ⋙ (pair_square S).compare) :
    U ≅ changeWeak f :=
  Functor.isoWhiskerRight ((pair_square R).comparison (lifts R)).counitIso.symm U ≪≫
    Functor.isoWhiskerLeft ((pair_square R).comparison (lifts R)).inverse i

/-- Compatibility of the vertical operation with independently supplied
changes on the two weak pullbacks. The hypotheses only compare their
restrictions to the common strict presentation. -/
def verticalChange
    (K : SourceLifts.Point (pairs R) ⥤ SourceLifts.Point (pairs S))
    (U : PairTarget R ⥤ PairTarget S)
    (V : NormalTarget R ⥤ NormalTarget S)
    (i : (pair_square R).compare ⋙ U ≅ K ⋙ (pair_square S).compare)
    (j : (vertical_square R).compare ⋙ (VerticalStack.comparison _ (splitZero R)).inverse ⋙ V ≅
      K ⋙ (vertical_square S).compare ⋙ (VerticalStack.comparison _ (splitZero S)).inverse) :
    U ⋙ (vertical S).functor ≅ (vertical R).functor ⋙ V := by
  let a := (pair_square R).comparison (lifts R)
  let b := (pair_square S).comparison (lifts S)
  let c := (vertical_square S).compare ⋙ (VerticalStack.comparison _ (splitZero S)).inverse
  exact Functor.isoWhiskerRight a.counitIso.symm (U ⋙ (vertical S).functor) ≪≫
    Functor.isoWhiskerLeft a.inverse
      (Functor.isoWhiskerRight i (vertical S).functor ≪≫
        Functor.isoWhiskerLeft K (Functor.isoWhiskerRight b.unitIso.symm c) ≪≫ j.symm)

def changeBase (f : R →+* S) : Map (ordinary R) (ordinary S) where
  labels := ⟨⟨FormalCircle.map f,map_unit _⟩,FormalCircle.map_mul _⟩
  points := push f
  target := map_act f

/-- Act on both velocities and on their comparison arrow directly. -/
def reindex (f : R →+* S) : PairTarget R ⥤ PairTarget S where
  obj x := ⟨(changeOne f).toFunctor.obj x.fst,(changeOne f).toFunctor.obj x.snd,
    (changeBase f).toFunctor.mapIso x.iso⟩
  map g := ⟨(changeOne f).toFunctor.map g.fst,(changeOne f).toFunctor.map g.snd,by
    have h := congrArg (changeBase f).toFunctor.map g.w
    rw [Functor.map_comp,Functor.map_comp] at h
    exact h⟩
  map_id _ := CategoricalPullback.hom_ext
    ((changeOne f).toFunctor.map_id _) ((changeOne f).toFunctor.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext
    ((changeOne f).toFunctor.map_comp _ _) ((changeOne f).toFunctor.map_comp _ _)

def reindexSquare (f : R →+* S) :
    (pair_square R).compare ⋙ reindex f ≅ (changePairs f).toFunctor ⋙ (pair_square S).compare :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Iso.refl (((pair_square R).compare ⋙ reindex f).obj x).fst)
    (Iso.refl (((pair_square R).compare ⋙ reindex f).obj x).snd) (by
    apply SourceLifts.Arrow.ext
    change (1 : Rot S)*1 = 1*FormalCircle.map f 1
    exact congrArg (fun g : Rot S => 1*g) (map_unit f).symm)) (by
      intro x y g
      apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext <;>
        exact (one_mul _).trans (mul_one _).symm)

def reindexSum (f : R →+* S) :
    reindex f ⋙ sum S ≅ sum R ⋙ (changeOne f).toFunctor :=
  Functor.isoWhiskerRight (changeWeakIso f _ (reindexSquare f)) (sum S) ≪≫ sumNatural f

end Orbifolds.VerticalAction
