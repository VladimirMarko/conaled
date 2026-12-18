import Applications.Orbifolds.ProbeTangent
import SquareKit.SmoothOpenArcs

/-! Vertical families at smooth stages, including stages with nilpotents. -/
noncomputable section
namespace Orbifolds.VerticalFamilies
open SquareKit SmoothAlgebra SmoothOpenArcs MixedTransport ProbeTangent
attribute [local instance] DualExtension.smoothStructure

variable {A R S : Type} [CommRing A] [Algebra ℝ A] [Structure A]
  [CommRing R] [Algebra ℝ R] [Structure R]
  [CommRing S] [Algebra ℝ S] [Structure S]

abbrev Arc (A R : Type) [CommRing A] [Algebra ℝ A] [Structure A]
    [CommRing R] [Algebra ℝ R] [Structure R] := Hom A (DualNumber R)

def foot (f : Arc A R) : Hom A R := residue.comp f
def zero (x : Hom A R) : Arc A R := DualExtension.inclusion.comp x

/-- A direction along a point of a possibly singular presentation. -/
def Along (x : Hom A R) := {f : Arc A R // foot f = x}

def rest (x : Hom A R) : Along x := ⟨zero x,rfl⟩

theorem base {x : Hom A R} (u : Along x) (a : A) : (u.val a).fst = x a :=
  congrArg (fun h : Hom A R => h a) u.property

def plus {x : Hom A R} (u v : Along x) : Along x :=
  ⟨{ toFun := fun a => ⟨x a, (u.val a).snd + (v.val a).snd⟩
     map_act := by
       intro n f z
       apply TrivSqZeroExt.ext
       · exact x.map_act _ _
       · change (u.val (act f z)).snd + (v.val (act f z)).snd = _
         rw [u.val.map_act,v.val.map_act]
         change differential f (fun i => (u.val (z i)).fst) _ +
           differential f (fun i => (v.val (z i)).fst) _ =
           differential f (fun i => x (z i)) (fun i => (u.val (z i)).snd + (v.val (z i)).snd)
         simp only [base]
         exact (ProbeTangent.additive f (fun i => x (z i))
           (fun i => (u.val (z i)).snd) (fun i => (v.val (z i)).snd)).symm },rfl⟩

abbrev Pairs (A R : Type) [CommRing A] [Algebra ℝ A] [Structure A]
    [CommRing R] [Algebra ℝ R] [Structure R] :=
  {p : Arc A R × Arc A R // foot p.1 = foot p.2}

def projected (h : Arc A (DualNumber R)) : Arc A R := (dual residue).comp h

def Vertical (h : Arc A (DualNumber R)) := projected h = zero (foot (foot h))

theorem vertical_iff (h : Arc A (DualNumber R)) :
    Vertical h ↔ ∀ a, (h a).snd.fst = 0 := by
  constructor
  · intro e a
    exact congrArg (fun k : Arc A R => (k a).snd) e
  · intro e
    exact Hom.ext fun a => TrivSqZeroExt.ext rfl (e a)

private theorem mixed {n : ℕ} (f : Operation n) (z : Fin n → DualNumber (DualNumber R))
    (e : ∀ i, (z i).snd.fst = 0) :
    (DualExtension.operation f z).snd.snd =
      differential f (fun i => (z i).fst.fst) (fun i => (z i).snd.snd) := by
  change (∑ i, DualExtension.operation (derivative f i) (fun j => (z j).fst) * (z i).snd).snd = _
  rw [TrivSqZeroExt.snd_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TrivSqZeroExt.snd_mul,e,op_smul_eq_mul,mul_zero,add_zero]
  rfl


def extract (h : Arc A (DualNumber R)) (e : Vertical h) : Arc A R where
  toFun a := ⟨(h a).fst.fst,(h a).snd.snd⟩
  map_act f z := by
    rw [h.map_act]
    exact TrivSqZeroExt.ext rfl (mixed f _ fun i => (vertical_iff h).mp e (z i))

/-- At the enlarged stage, add the lifted vector to the constant path. -/
def stageSum (p : Pairs A R) : Arc A (DualNumber R) :=
  let x := zero (foot p.val.2)
  let a : Along x := ⟨vertical.comp p.val.1, by
    apply Hom.ext
    intro z
    change (vertical (p.val.1 z)).fst = _
    rw [vertical_apply]
    exact TrivSqZeroExt.ext (congrArg (fun k : Hom A R => k z) p.property) rfl⟩
  let b : Along x := ⟨(dual DualExtension.inclusion).comp p.val.2,rfl⟩
  (plus a b).val

def assemble (p : Pairs A R) : Arc A (DualNumber R) := flip.comp (stageSum p)

theorem assemble_apply (p : Pairs A R) (z : A) :
    assemble p z = ⟨p.val.2 z,⟨0,(p.val.1 z).snd⟩⟩ := by
  change flip (⟨zero (foot p.val.2) z, (vertical (p.val.1 z)).snd +
    (dual DualExtension.inclusion (p.val.2 z)).snd⟩ : DualNumber (DualNumber R)) = _
  refine (flip_apply (R := R) _).trans ?_
  rw [vertical_apply]
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext
    · rfl
    · change 0 + (p.val.2 z).snd = _
      exact zero_add _
  · apply TrivSqZeroExt.ext
    · rfl
    · change (p.val.1 z).snd + 0 = _
      exact add_zero _

def classify : Pairs A R ≃ {h : Arc A (DualNumber R) // Vertical h} where
  toFun p := ⟨assemble p, (vertical_iff _).mpr fun a => by rw [assemble_apply]; rfl⟩
  invFun h := ⟨(extract h.val h.property, foot h.val),rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Hom.ext
      intro a
      change (⟨(assemble p a).fst.fst,(assemble p a).snd.snd⟩ : DualNumber R) = _
      rw [assemble_apply]
      exact TrivSqZeroExt.ext (congrArg (fun k : Hom A R => k a) p.property.symm) rfl
    · apply Hom.ext
      intro a
      change (assemble p a).fst = _
      rw [assemble_apply]
      rfl
  right_inv h := by
    apply Subtype.ext
    apply Hom.ext
    intro a
    rw [assemble_apply]
    exact TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext ((vertical_iff _).mp h.property a).symm rfl)

theorem factor (h : Arc A (DualNumber R)) (e : Vertical h) :
    ∃! p : Pairs A R, assemble p = h := by
  refine ⟨classify.symm ⟨h,e⟩, congrArg Subtype.val (classify.apply_symm_apply _), ?_⟩
  intro p hp
  exact (Equiv.eq_symm_apply _).mpr (Subtype.ext hp)

def change (k : Hom R S) (p : Pairs A R) : Pairs A S :=
  ⟨((dual k).comp p.val.1,(dual k).comp p.val.2),congrArg (Hom.comp k) p.property⟩

theorem natural (k : Hom R S) (p : Pairs A R) :
    assemble (change k p) = (dual (dual k)).comp (assemble p) := by
  apply Hom.ext
  intro a
  rw [assemble_apply]
  change _ = dual (dual k) (assemble p a)
  rw [assemble_apply]
  exact TrivSqZeroExt.ext rfl (TrivSqZeroExt.ext k.toAlgHom.map_zero.symm rfl)

theorem along_ext {x : Hom A R} {u v : Along x}
    (h : ∀ a, (u.val a).snd = (v.val a).snd) : u = v :=
  Subtype.ext (Hom.ext fun a => TrivSqZeroExt.ext ((base u a).trans (base v a).symm) (h a))

theorem plus_zero {x : Hom A R} (u : Along x) : plus u (rest x) = u :=
  along_ext fun _ => add_zero _

theorem plus_comm {x : Hom A R} (u v : Along x) : plus u v = plus v u :=
  along_ext fun _ => add_comm _ _

theorem plus_assoc {x : Hom A R} (u v w : Along x) :
    plus (plus u v) w = plus u (plus v w) := along_ext fun _ => add_assoc _ _ _

def move (k : Hom R S) {x : Hom A R} (u : Along x) : Along (k.comp x) :=
  ⟨(dual k).comp u.val,congrArg (Hom.comp k) u.property⟩

theorem move_plus (k : Hom R S) {x : Hom A R} (u v : Along x) :
    move k (plus u v) = plus (move k u) (move k v) :=
  along_ext fun _ => k.map_add _ _

/-- Maps out of the glued probe in Taylor coordinates. All products of
two infinitesimal generators vanish, so each column uses just df. -/
structure Glued (A R : Type) [CommRing A] [Algebra ℝ A] [Structure A]
    [CommRing R] [Algebra ℝ R] [Structure R] (n : ℕ) where
  point : Hom A R
  coeff : A → Fin n → R
  law {m : ℕ} (f : Operation m) (z : Fin m → A) (i : Fin n) :
    coeff (act f z) i = differential f (fun j => point (z j)) (fun j => coeff (z j) i)

def axes (x : Hom A R) (n : ℕ) :
    {g : Glued A R n // g.point = x} ≃ (Fin n → Along x) where
  toFun g i := ⟨{toFun a := ⟨g.val.point a,g.val.coeff a i⟩
                 map_act f z := TrivSqZeroExt.ext (g.val.point.map_act f z) (g.val.law f z i)},
                 g.property⟩
  invFun u := ⟨⟨x,fun a i => ((u i).val a).snd,by
    intro m f z i
    rw [(u i).val.map_act]
    change differential f (fun j => ((u i).val (z j)).fst) _ = _
    simp only [base]⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨y,c,h⟩,rfl⟩
    rfl
  right_inv u := funext fun _ => along_ext fun _ => rfl

def shift (k : Hom R S) (h : Arc A (DualNumber R)) : Arc A (DualNumber S) :=
  (dual (dual k)).comp h

theorem shifted (k : Hom R S) (p : Pairs A R) :
    assemble (change k p) = shift k (assemble p) := natural _ _

abbrev Plane (R : Type) [CommRing R] (n : ℕ) := TrivSqZeroExt R (Fin n → R)

variable {n : ℕ}

local instance planeStructure : Structure (Plane R n) where
  act f z := ⟨act f (fun i => (z i).fst),
    fun j => differential f (fun i => (z i).fst) (fun i => (z i).snd j)⟩
  projection i z := TrivSqZeroExt.ext (Structure.projection _ _)
    (funext fun j => differential_projection i (fun i => (z i).fst) (fun i => (z i).snd j))
  substitute f g z := TrivSqZeroExt.ext (Structure.substitute _ _ _)
    (funext fun j => differential_chain f g (fun i => (z i).fst) (fun i => (z i).snd j))
  constant m a z := TrivSqZeroExt.ext (Structure.constant _ _ _)
    (funext fun j => differential_constant m a (fun i => (z i).fst) (fun i => (z i).snd j))
  addition z := TrivSqZeroExt.ext (Structure.addition _)
    (funext fun j => differential_addition (fun i => (z i).fst) (fun i => (z i).snd j))
  multiplication z := by
    apply TrivSqZeroExt.ext (Structure.multiplication _)
    funext j
    change differential multiplication (fun i => (z i).fst) (fun i => (z i).snd j) =
      (z 0).fst * (z 1).snd j + (z 0).snd j * (z 1).fst
    rw [differential_multiplication]
    simp only [mul_comm]

def planeMaps : Hom A (Plane R n) ≃ Glued A R n where
  toFun h := {
    point := ⟨fun a => (h a).fst,by
      intro m f z
      rw [h.map_act]
      rfl⟩
    coeff a := (h a).snd
    law f z i := by rw [h.map_act]; rfl }
  invFun g := ⟨fun a => ⟨g.point a,g.coeff a⟩,fun f z =>
    TrivSqZeroExt.ext (g.point.map_act f z) (funext (g.law f z))⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- The diagonal from a single dual direction to the square-zero plane. -/
def sumAxes : Hom (Plane R 2) (DualNumber R) where
  toFun z := ⟨z.fst,z.snd 0 + z.snd 1⟩
  map_act f z := by
    refine TrivSqZeroExt.ext rfl ?_
    exact (ProbeTangent.additive f (fun i => (z i).fst)
      (fun i => (z i).snd 0) (fun i => (z i).snd 1)).symm

def fiberPower (x : Hom A R) (n : ℕ) :
    {g : Hom A (Plane R n) // (planeMaps g).point = x} ≃ (Fin n → Along x) :=
  (planeMaps.subtypeEquiv (p := fun g => (planeMaps g).point = x)
    (q := fun g => g.point = x) (fun _ => Iff.rfl)).trans (axes x n)

theorem add_map {x : Hom A R} (u v : Along x) :
    sumAxes.comp ((fiberPower x 2).symm ![u,v]).val = (plus u v).val := rfl

def planeChange (k : Hom R S) : Hom (Plane R n) (Plane S n) where
  toFun z := ⟨k z.fst,fun i => k (z.snd i)⟩
  map_act f z := by
    refine TrivSqZeroExt.ext (k.map_act _ _) ?_
    funext i
    exact congrArg TrivSqZeroExt.snd ((MixedTransport.dual k).map_act f
      (fun j => ⟨(z j).fst,(z j).snd i⟩))

theorem fiber_natural (k : Hom R S) (x : Hom A R) (u : Fin n → Along x) :
    (planeChange k).comp ((fiberPower x n).symm u).val =
      ((fiberPower (k.comp x) n).symm (fun i => move k (u i))).val := rfl


theorem lift_twice (z : DualNumber R) :
    vertical (vertical z) = MixedTransport.dual vertical (vertical z) := by
  rw [vertical_apply,vertical_apply]
  change _ = (⟨vertical _,vertical _⟩ : DualNumber (DualNumber (DualNumber R)))
  rw [vertical_apply,vertical_apply]
  rfl

/-- Exchange the untouched axis past both factors of the split axis. -/
theorem exchange (z : DualNumber (DualNumber R)) :
    MixedTransport.dual flip (flip (MixedTransport.dual vertical z)) = vertical (flip z) := by
  rw [vertical_apply (R := DualNumber R),flip_apply,flip_apply]
  simp only [MixedTransport.dual,vertical_apply,flip_apply]
  rfl

def liftAlong {x : Hom A R} (u : Along x) : Along (zero x) :=
  ⟨vertical.comp u.val,by
    apply Hom.ext
    intro a
    change (vertical (u.val a)).fst = _
    rw [vertical_apply]
    exact TrivSqZeroExt.ext (base u a) rfl⟩

theorem lift_plus {x : Hom A R} (u v : Along x) :
    liftAlong (plus u v) = plus (liftAlong u) (liftAlong v) := by
  apply along_ext
  intro a
  change (vertical ((plus u v).val a)).snd =
    (vertical (u.val a)).snd + (vertical (v.val a)).snd
  rw [vertical_apply,vertical_apply,vertical_apply]
  refine TrivSqZeroExt.ext ?_ rfl
  exact (zero_add _).symm

open CategoryTheory SmoothPresentationSite SmoothGeometricKL
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {X Y : Sh}

/-- Two tangent families over a shared base, natural on all stages. -/
def Family (A : Type) [CommRing A] [Algebra ℝ A] [Structure A] (X : Sh) :=
  {p : ∀ B : Code, X.obj.obj (atStage B) → Pairs A (Carrier B) //
    ∀ {B C : Code} (f : B ⟶ C) z, p C (X.obj.map (stageMap f) z) = change (smoothMap f) (p B z)}

def Double (A : Type) [CommRing A] [Algebra ℝ A] [Structure A] (X : Sh) :=
  {h : ∀ B : Code, X.obj.obj (atStage B) → Arc A (DualNumber (Carrier B)) //
    ∀ {B C : Code} (f : B ⟶ C) z, h C (X.obj.map (stageMap f) z) =
      shift (smoothMap f) (h B z)}

def familyLift (p : Family A X) : Double A X :=
  ⟨fun B z => assemble (p.val B z),by
    intro B C f z
    exact (congrArg assemble (p.property f z)).trans (shifted _ _)⟩

theorem unique_family (h : Double A X) (e : ∀ B z, Vertical (h.val B z)) :
    ∃! p : Family A X, familyLift p = h := by
  let p := fun B z => classify.symm ⟨h.val B z,e B z⟩
  have fac (B) (z) : assemble (p B z) = h.val B z :=
    congrArg Subtype.val (classify.apply_symm_apply _)
  have inj {R : Type} [CommRing R] [Algebra ℝ R] [Structure R] :
      Function.Injective (assemble (A := A) (R := R)) :=
    fun _ _ eq => classify.injective (Subtype.ext eq)
  refine ⟨⟨p,?_⟩,Subtype.ext (funext fun B => funext (fac B)),?_⟩
  · intro B C f z
    apply inj
    rw [fac,shifted,fac,h.property]
  · intro q eq
    apply Subtype.ext
    funext B z
    apply inj
    rw [fac]
    exact congrArg (fun r : Double A X => r.val B z) eq

def pull (f : Y ⟶ X) (p : Family A X) : Family A Y :=
  ⟨fun B z => p.val B (f.hom.app _ z),by
    intro B C k z
    exact (congrArg (p.val C) (NatTrans.naturality_apply f.hom (stageMap k) z)).trans
      (p.property k _)⟩

theorem pull_factor (f : Y ⟶ X) (p : Family A X) (h : Double A X) (e : familyLift p = h)
    (B : Code) (z : Y.obj.obj (atStage B)) :
    (familyLift (pull f p)).val B z = h.val B (f.hom.app _ z) := by subst h; rfl

/-- Each further independent parameter just changes the test sheaf. -/
def tower (X : Sh) : ℕ → Sh
  | 0 => X
  | n+1 => SheafRelation.product SmoothOpenSite.infinitesimal (tower X n)

theorem iterated (n : ℕ) (h : Double A (tower X n)) (e : ∀ B z, Vertical (h.val B z)) :
    ∃! p : Family A (tower X n), familyLift p = h := unique_family h e

local notation "δ" => SmoothPresentationSite.dual
open SmoothOpenSite

def unpack (k : Hom R (DualNumber S)) (h : Arc A R) : Arc A (DualNumber S) :=
  (MixedTransport.dual k).comp h

theorem arc_ext {h k : Arc A R} (e : ∀ a, h a = k a) : h = k := Hom.ext e

def raw (B : Code) (h : Hom A (Carrier (δ (δ B)))) :
    Arc A (DualNumber (Carrier B)) :=
  unpack (dualToActual B) ((dualToActual (δ B)).comp h)

theorem raw_map {B C : Code} (f : B ⟶ C) (h : Hom A (Carrier (δ (δ B)))) :
    raw C ((smoothMap (dualMap (dualMap f))).comp h) = shift (smoothMap f) (raw B h) := by
  apply arc_ext
  intro a
  change MixedTransport.dual (dualToActual C)
    (dualToActual (δ C) (smoothMap (dualMap (dualMap f)) (h a))) = _
  rw [dualMap_actual]
  exact TrivSqZeroExt.ext (dualMap_actual f _) (dualMap_actual f _)

/-- Put the inner tangent coordinate first. -/
def orient : Arc A (DualNumber R) ≃ Arc A (DualNumber R) where
  toFun h := flip.comp h
  invFun h := flip.comp h
  left_inv h := arc_ext fun a => involution (h a)
  right_inv h := arc_ext fun a => involution (h a)

def decode (B : Code) (h : Hom A (Carrier (δ (δ B)))) : Arc A (DualNumber (Carrier B)) := orient (raw B h)

theorem decode_map {B C : Code} (f : B ⟶ C) (h : Hom A (Carrier (δ (δ B)))) :
    decode C ((smoothMap (dualMap (dualMap f))).comp h) = shift (smoothMap f) (decode B h) := by
  unfold decode
  rw [raw_map]
  exact arc_ext fun a => (natural_flip (smoothMap f) (raw B h a)).symm

theorem projected_orient (h : Arc A (DualNumber R)) : projected (orient h) = foot h := by
  apply arc_ext
  intro a
  change (⟨(flip (h a)).fst.fst,(flip (h a)).snd.fst⟩ : DualNumber R) = _
  rw [flip_apply]
  rfl

theorem foot_orient (h : Arc A (DualNumber R)) : foot (orient h) = projected h := by
  apply arc_ext
  intro a
  change (flip (h a)).fst = _
  rw [flip_apply]
  rfl

theorem tangent_projection (B : Code) (h : Hom A (Carrier (δ (δ B)))) :
    projected (decode B h) =
      (dualToActual B).comp ((smoothMap (dualZero (δ B))).comp h) := by
  rw [decode,projected_orient]
  apply arc_ext
  intro a
  exact congrArg (dualToActual B) (dualZero_actual (δ B) (h a)).symm

theorem outer_projection (B : Code) (h : Hom A (Carrier (δ (δ B)))) :
    foot (decode B h) =
      (dualToActual B).comp ((smoothMap (dualMap (dualZero B))).comp h) := by
  rw [decode,foot_orient]
  apply arc_ext
  intro a
  change _ = dualToActual B (smoothMap (dualMap (dualZero B)) (h a))
  rw [dualMap_actual]
  exact TrivSqZeroExt.ext (dualZero_actual B _).symm (dualZero_actual B _).symm

def readStage (M : Code) (h : X ⟶ dualSheaf (dualSheaf (rep M))) : Double (Carrier M) X :=
  ⟨fun B z => raw B (smoothMap (h.hom.app (atStage B) z).unop),by
    intro B C f z
    exact (congrArg (fun t => raw C (smoothMap (Quiver.Hom.unop t)))
      (NatTrans.naturality_apply h.hom (stageMap f) z)).trans (raw_map f _)⟩

private def post {B C : Type} [CommRing B] [Algebra ℝ B] [Structure B]
    [CommRing C] [Algebra ℝ C] [Structure C] (f : Hom B C) (g : Hom C B)
    (i : g.comp f = Hom.ident) (j : f.comp g = Hom.ident) :
    Hom A B ≃ Hom A C where
  toFun := Hom.comp f
  invFun := Hom.comp g
  left_inv h := by rw [Hom.comp_assoc,i,Hom.ident_comp]
  right_inv h := by rw [Hom.comp_assoc,j,Hom.ident_comp]

private def postDual (f : Hom R S) (g : Hom S R) (i : g.comp f = Hom.ident)
    (j : f.comp g = Hom.ident) : Arc A R ≃ Arc A S :=
  post (MixedTransport.dual f) (MixedTransport.dual g)
    (by
      have e (x : R) : g (f x) = x := congrArg (fun k : Hom R R => k x) i
      exact Hom.ext fun x => TrivSqZeroExt.ext (e _) (e _))
    (by
      have e (x : S) : f (g x) = x := congrArg (fun k : Hom S S => k x) j
      exact Hom.ext fun x => TrivSqZeroExt.ext (e _) (e _))

def atDouble (B : Code) : Hom A (Carrier (δ (δ B))) ≃ Arc A (DualNumber (Carrier B)) :=
  (post (dualToActual (δ B)) (dualFromActual (δ B))
    (dual_comparison_inverse_rev _) (dual_comparison_inverse _)).trans
  (postDual (dualToActual B) (dualFromActual B)
    (dual_comparison_inverse_rev B) (dual_comparison_inverse B))

def stages (M : Code) : (X ⟶ dualSheaf (dualSheaf (rep M))) ≃ Double (Carrier M) X where
  toFun := readStage M
  invFun h := ⟨{
    app B := ↾fun z => Quiver.Hom.op (X := M) (Y := δ (δ B.unop.unop))
      ((atDouble B.unop.unop).symm (h.val _ z))
    naturality B C f := by
      ext z
      apply Quiver.Hom.unop_inj
      apply (atDouble C.unop.unop (A := Carrier M)).injective
      change atDouble _ ((atDouble _).symm (h.val _ (X.obj.map f z))) =
        raw _ ((smoothMap (dualMap (dualMap f.unop.unop))).comp
          ((atDouble _).symm (h.val _ z)))
      rw [Equiv.apply_symm_apply,raw_map]
      exact (h.property f.unop.unop z).trans
        (congrArg (shift (smoothMap f.unop.unop))
          ((atDouble _).apply_symm_apply (h.val _ z)).symm) }⟩
  left_inv h := by
    ext B z
    exact congrArg (Quiver.Hom.op (X := M) (Y := δ (δ B.unop.unop))) ((atDouble B.unop.unop (A := Carrier M)).symm_apply_apply
      (smoothMap (h.hom.app B z).unop))
  right_inv h := Subtype.ext (funext fun B => funext fun z =>
    (atDouble B).apply_symm_apply (h.val B z))

def rotate (h : Double A X) : Double A X :=
  ⟨fun B z => orient (h.val B z),by
    intro B C f z
    refine (congrArg orient (h.property f z)).trans ?_
    exact arc_ext fun a => (natural_flip (smoothMap f) (h.val B z a)).symm⟩

theorem rotate_involutive (h : Double A X) : rotate (rotate h) = h :=
  Subtype.ext (funext fun B => funext fun z => orient.left_inv (h.val B z))

def represented (M : Code) : (X ⟶ dualSheaf (dualSheaf (rep M))) ≃ Double (Carrier M) X :=
  (stages M).trans ⟨rotate,rotate,rotate_involutive,rotate_involutive⟩

abbrev read (M : Code) (h : X ⟶ dualSheaf (dualSheaf (rep M))) := represented M h

end Orbifolds.VerticalFamilies
