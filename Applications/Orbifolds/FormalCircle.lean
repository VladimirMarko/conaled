import SquareKit.SplitFunctionSheaf
import Applications.Orbifolds.OrbitCore
import SquareKit.SmoothDualSheaf
import SquareKit.SmoothRealPointCovers

/-! The first extension of the circle equation on smooth algebra stages. -/
noncomputable section
namespace Orbifolds.FormalCircle
open CategoryTheory SquareKit SmoothPresentationSite SmoothGeometricKL

abbrev Vec (R : Type) := R × R
variable {R S : Type} [CommRing R] [CommRing S]

@[ext] structure Rot (R : Type) [CommRing R] where
  x : R
  y : R
  norm : x*x + y*y = 1

def unit (R : Type) [CommRing R] : Rot R := ⟨1,0,by simp⟩
def inv (g : Rot R) : Rot R := ⟨g.x,-g.y,by simpa using g.norm⟩
def act (g : Rot R) (z : Vec R) : Vec R :=
  (g.x*z.1 - g.y*z.2,g.y*z.1 + g.x*z.2)

def mul (g h : Rot R) : Rot R :=
  ⟨g.x*h.x-g.y*h.y,g.y*h.x+g.x*h.y,by
    linear_combination (h.x*h.x+h.y*h.y)*g.norm + h.norm⟩

def map (f : R →+* S) (g : Rot R) : Rot S :=
  ⟨f g.x,f g.y,by simpa using congrArg f g.norm⟩

theorem map_unit (f : R →+* S) : map f (unit R) = unit S := by ext <;> simp [map,unit]

theorem map_inv (f : R →+* S) (g : Rot R) : map f (inv g) = inv (map f g) := by
  ext <;> simp [map,inv]

def push (f : R →+* S) (z : Vec R) : Vec S := (f z.1,f z.2)

theorem map_act (f : R →+* S) (g : Rot R) (z : Vec R) :
    push f (act g z) = act (map f g) (push f z) := by simp [push,act,map]

theorem map_mul (f : R →+* S) (g h : Rot R) :
    map f (mul g h) = mul (map f g) (map f h) := by ext <;> simp [map,mul]

def split (z : Vec (DualNumber R)) : Vec R × Vec R :=
  ((z.1.fst,z.2.fst),(z.1.snd,z.2.snd))

def unpack (R : Type) [CommRing R] : Vec (DualNumber R) ≃ Vec R × Vec R where
  toFun := split
  invFun p := (⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def spin (g : Rot R) (a : R) : Rot (DualNumber R) :=
  ⟨⟨g.x,-a*g.y⟩,⟨g.y,a*g.x⟩,by
    apply TrivSqZeroExt.ext
    · exact g.norm
    · change g.x*(-a*g.y) + (-a*g.y)*g.x + (g.y*(a*g.x)+(a*g.x)*g.y) = 0
      ring⟩

def base (q : Rot (DualNumber R)) : Rot R :=
  ⟨q.x.fst,q.y.fst,congrArg TrivSqZeroExt.fst q.norm⟩

def speed (q : Rot (DualNumber R)) := q.x.fst*q.y.snd - q.y.fst*q.x.snd

theorem speed_spin (g : Rot R) (a : R) : speed (spin g a) = a := by
  change g.x*(a*g.x) - g.y*(-a*g.y) = _
  linear_combination a*g.norm

variable [Algebra ℝ R]

theorem perpendicular (q : Rot (DualNumber R)) :
    q.x.fst*q.x.snd + q.y.fst*q.y.snd = 0 := by
  have e := congrArg TrivSqZeroExt.snd q.norm
  simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,TrivSqZeroExt.snd_one] at e
  have two : IsUnit (2 : R) := by
    simpa only [← one_add_one_eq_two,_root_.map_add,map_one] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map (algebraMap ℝ R)
  apply two.mul_right_inj.mp
  linear_combination e

def angular (R : Type) [CommRing R] [Algebra ℝ R] : Rot (DualNumber R) ≃ Rot R × R where
  toFun q := (base q,speed q)
  invFun p := spin p.1 p.2
  right_inv p := Prod.ext rfl (speed_spin _ _)
  left_inv q := by
    have e : q.x.fst*q.x.fst + q.y.fst*q.y.fst = 1 := (base q).norm
    apply Rot.ext <;> apply TrivSqZeroExt.ext
    · rfl
    · change -speed q * q.y.fst = q.x.snd
      unfold speed
      linear_combination q.x.snd*e - q.x.fst*perpendicular q
    · rfl
    · change speed q * q.x.fst = q.y.snd
      unfold speed
      linear_combination q.y.snd*e - q.y.fst*perpendicular q


omit [Algebra ℝ R] in
theorem spin_unit : spin (unit R) 0 = unit _ := by
  ext <;> simp [spin,unit]

omit [Algebra ℝ R] in
theorem spin_inv (g : Rot R) (a : R) : inv (spin g a) = spin (inv g) (-a) := by
  apply Rot.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · change -a*g.y = - -a * -g.y
    ring
  · rfl
  · change -(a*g.x) = -a*g.x
    ring

omit [Algebra ℝ R] in
theorem spin_mul (g h : Rot R) (a b : R) :
    mul (spin g a) (spin h b) = spin (mul g h) (a+b) := by
  apply Rot.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · simp only [mul,TrivSqZeroExt.snd_sub,DualNumber.snd_mul]
    dsimp [spin]
    ring
  · rfl
  · simp only [mul,TrivSqZeroExt.snd_add,DualNumber.snd_mul]
    dsimp [spin]
    ring

def velocity (g : Rot R) (a : R) (z v : Vec R) : Vec R :=
  act g (v.1-a*z.2,v.2+a*z.1)

omit [Algebra ℝ R] in
theorem spin_act (g : Rot R) (a : R) (p : Vec R × Vec R) :
    split (act (spin g a) ((unpack R).symm p)) =
      (act g p.1,velocity g a p.1 p.2) := by
  have eu : (unpack R).symm p = (⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩) := rfl
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [split,act,TrivSqZeroExt.snd_sub,DualNumber.snd_mul]
    rw [eu]
    dsimp [spin,velocity,act]
    ring
  · simp only [split,act,TrivSqZeroExt.snd_add,DualNumber.snd_mul]
    rw [eu]
    dsimp [spin,velocity,act]
    ring

attribute [local instance] SmoothAlgebra.DualExtension.smoothStructure

def actual (A : Code) : Carrier (dual A) ≃+* DualNumber (Carrier A) where
  toFun := dualToActual A
  invFun := dualFromActual A
  left_inv z := congrArg (fun f => SmoothAlgebra.Hom.toFun f z) (dual_comparison_inverse_rev A)
  right_inv z := congrArg (fun f => SmoothAlgebra.Hom.toFun f z) (dual_comparison_inverse A)
  map_add' := (dualToActual A).map_add
  map_mul' := (dualToActual A).map_mul

omit [Algebra ℝ R] in
def change (e : R ≃+* S) : Rot R ≃ Rot S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv g := by ext <;> simp [map]
  right_inv g := by ext <;> simp [map]

def rotations (A : Code) : Rot (Carrier (dual A)) ≃ Rot (Carrier A) × Carrier A :=
  (change (actual A)).trans (angular _)

def planes (A : Code) : Vec (Carrier (dual A)) ≃ Vec (Carrier A) × Vec (Carrier A) :=
  (Equiv.prodCongr (actual A).toEquiv (actual A).toEquiv).trans (unpack _)

theorem rotations_natural {A B : Code} (f : A ⟶ B) (g : Rot (Carrier (dual A))) :
    rotations B (map (ringMap (dualMap f)) g) =
      (map (ringMap f) (rotations A g).1,ringMap f (rotations A g).2) := by
  have e (z : Carrier (dual A)) : actual B ((smoothMap (dualMap f)).toAlgHom z) =
      (⟨ringMap f (actual A z).fst,ringMap f (actual A z).snd⟩ : DualNumber (Carrier B)) :=
    dualMap_actual f z
  ext <;> simp [rotations,change,map,angular,base,speed,e]

theorem planes_natural {A B : Code} (f : A ⟶ B) (z : Vec (Carrier (dual A))) :
    planes B (push (ringMap (dualMap f)) z) =
      (push (ringMap f) (planes A z).1,push (ringMap f) (planes A z).2) := by
  change split (dualToActual B (smoothMap (dualMap f) z.1),dualToActual B (smoothMap (dualMap f) z.2)) = _
  rw [dualMap_actual,dualMap_actual]
  rfl

theorem stage_act (A : Code) (g : Rot (Carrier (dual A))) (z : Vec (Carrier (dual A))) :
    planes A (act g z) =
      (act (rotations A g).1 (planes A z).1,
        velocity (rotations A g).1 (rotations A g).2 (planes A z).1 (planes A z).2) := by
  let f := (actual A).toRingHom
  change split (push f (act g z)) = _
  rw [map_act]
  have e := spin_act ((rotations A g).1) ((rotations A g).2) (planes A z)
  have k : spin (rotations A g).1 (rotations A g).2 = map f g :=
    (angular _).symm_apply_apply _
  rw [k] at e
  exact e

theorem stage_mul (A : Code) (g h : Rot (Carrier (dual A))) :
    rotations A (mul g h) =
      (mul (rotations A g).1 (rotations A h).1,(rotations A g).2+(rotations A h).2) := by
  apply (angular (Carrier A)).symm.injective
  change (angular _).symm (angular _ (map (actual A).toRingHom (mul g h))) = spin _ _
  rw [Equiv.symm_apply_apply,map_mul,← spin_mul]
  exact congrArg₂ mul ((angular _).symm_apply_apply _).symm ((angular _).symm_apply_apply _).symm

theorem stage_unit (A : Code) : rotations A (unit _) = (unit _,0) := by
  apply (angular (Carrier A)).symm.injective
  change (angular _).symm (angular _ (map (actual A).toRingHom (unit _))) = spin _ _
  rw [Equiv.symm_apply_apply,spin_unit]
  exact map_unit _

theorem stage_inv (A : Code) (g : Rot (Carrier (dual A))) :
    rotations A (inv g) = (inv (rotations A g).1,-(rotations A g).2) := by
  apply (angular (Carrier A)).symm.injective
  change (angular _).symm (angular _ (map (actual A).toRingHom (inv g))) = spin _ _
  rw [Equiv.symm_apply_apply,← spin_inv]
  have h : spin (rotations A g).1 (rotations A g).2 = map (actual A).toRingHom g :=
    (angular _).symm_apply_apply _
  rw [h]
  exact map_inv _ _

open SmoothOpenSite SheafRelation SplitFunctionSheaf
local notation "line" => SmoothOpenSite.scalar

abbrev plane := product line line

def radius : plane ⟶ line := ⟨{
  app U := ↾fun z => z.1*z.1 + z.2*z.2
  naturality U V k := by
    ext z
    exact (show ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : R),
      f x*f x + f y*f y = f (x*x+y*y) from by
        intros; rw [_root_.map_add,_root_.map_mul,_root_.map_mul]) (ringMap k.unop.unop) z.1 z.2 }⟩

def one : plane ⟶ line := ⟨{
  app U := ↾fun _ => 1
  naturality U V k := by
    ext z
    exact (map_one (ringMap k.unop.unop)).symm }⟩

def locus : Sheaf SmoothOpenSite.topology Type :=
  ⟨(equalizerData radius one).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 (equalizer_isSheaf _ _)⟩

def coordinates (A : Code) : locus.obj.obj (atStage A) ≃ Rot (Carrier A) where
  toFun p := ⟨p.val.1,p.val.2,p.property⟩
  invFun g := ⟨(g.x,g.y),g.norm⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

def infinitesimal (A : Code) :
    (SheafFunction.exponential D locus).obj.obj (atStage A) ≃ Rot (Carrier A) × Carrier A :=
  (dualSectionsEquiv locus A).trans ((coordinates (dual A)).trans (rotations A))

theorem infinitesimal_natural {A B : Code} (f : A ⟶ B)
    (s : (SheafFunction.exponential D locus).obj.obj (atStage A)) :
    infinitesimal B ((SheafFunction.exponential D locus).obj.map (stageMap f) s) =
      (map (ringMap f) (infinitesimal A s).1,ringMap f (infinitesimal A s).2) := by
  unfold infinitesimal
  simp only [Equiv.trans_apply, dualSectionsEquiv_natural]
  exact rotations_natural f (coordinates _ (dualSectionsEquiv locus _ s))


def motion : product locus plane ⟶ plane := ⟨{
  app U := ↾fun p => act (coordinates U.unop.unop p.1) p.2
  naturality U V k := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (map_act (ringMap k.unop.unop) (coordinates U.unop.unop p.1) p.2).symm }⟩

def velocities (A : Code) :
    (SheafFunction.exponential D plane).obj.obj (atStage A) ≃ Vec (Carrier A) × Vec (Carrier A) :=
  (dualSectionsEquiv plane A).trans (planes A)

theorem action_sections (A : Code)
    (s : (SheafFunction.exponential D locus).obj.obj (atStage A))
    (p : (SheafFunction.exponential D plane).obj.obj (atStage A)) :
    planes A (motion.hom.app (atStage (dual A))
      (dualSectionsEquiv locus A s,dualSectionsEquiv plane A p)) =
        (act (infinitesimal A s).1 (velocities A p).1,
         velocity (infinitesimal A s).1 (infinitesimal A s).2
           (velocities A p).1 (velocities A p).2) :=
  stage_act A (coordinates _ (dualSectionsEquiv locus A s)) (dualSectionsEquiv plane A p)

end Orbifolds.FormalCircle
