import Applications.Orbifolds.FormalCircle
import SquareKit.SheafPredicate
import SquareKit.SheafGroupoidPrincipalBibundle

/-! The two axes glued as a sheaf union. -/
noncomputable section
namespace Orbifolds.Axes
open CategoryTheory Opposite SquareKit SmoothPresentationSite SmoothOpenSite SmoothGeometricKL
open FormalCircle

abbrev pt := free 0
abbrev disk := dual pt

theorem point_cover (R : Sieve (op pt)) (h : R ∈ SmoothOpenSite.topology _) : R (𝟙 _) := by
  obtain ⟨Y,f,hf,g,e⟩ := realPoint_lift R h (𝟙 _)
  exact e ▸ R.downward_closed hf g

theorem disk_cover (R : Sieve (op disk)) (h : R ∈ SmoothOpenSite.topology _) : R (𝟙 _) := by
  have e := point_cover _ (dualParameterSieve_cover R h pt (𝟙 _))
  change R ((dualMap (𝟙 pt)).op ≫ 𝟙 _) at e
  simpa only [dualMap_id,op_id,Category.id_comp] using e

def axis (i : Bool) : Subfunctor plane.obj where
  obj U := {p | (if i then p.1 else p.2) = 0}
  map := by
    intro U V k p h
    change (if i then ringMap k.unop.unop p.1 else ringMap k.unop.unop p.2) = 0
    change (if i then p.1 else p.2) = 0 at h
    rw [← apply_ite (ringMap k.unop.unop),h,map_zero]

abbrev axes := SheafPredicate.join (axis true) (axis false)
abbrev wedge := SheafPredicate.subtype axes (SheafPredicate.join_closed _ _)

theorem branches (x : Vec (Carrier disk)) :
    x ∈ axes.obj (atStage disk) ↔ x.1 = 0 ∨ x.2 = 0 := by
  constructor
  · intro h
    exact disk_cover (((axis true) ⊔ (axis false)).sieveOfSection (U := atStage disk) x) h
  · intro h
    exact ((axis true ⊔ axis false).le_sheafify SmoothOpenSite.topology) _ h


local notation "line" => SmoothOpenSite.scalar

def x : wedge ⟶ line := SheafPredicate.inclusion axes (SheafPredicate.join_closed _ _) ≫
  SheafRelation.fst line line

def y : wedge ⟶ line := SheafPredicate.inclusion axes (SheafPredicate.join_closed _ _) ≫
  SheafRelation.snd line line

abbrev Arc (F : Sheaf SmoothOpenSite.topology Type) := F.obj.obj (atStage disk)

def origin {F : Sheaf SmoothOpenSite.topology Type} (s : Arc F) :=
  F.obj.map (stageMap (dualZero pt)) s

def evaluate (f : wedge ⟶ line) (s : Arc wedge) : Carrier pt :=
  (actual pt (f.hom.app (atStage disk) s)).snd

theorem zero_speed : (actual pt 0).snd = 0 :=
  congrArg TrivSqZeroExt.snd (dualToActual pt).toAlgHom.map_zero

theorem either_zero (s : Arc wedge) : evaluate x s = 0 ∨ evaluate y s = 0 := by
  change (actual pt s.val.1).snd = 0 ∨ (actual pt s.val.2).snd = 0
  rcases (branches s.val).mp s.property with h|h
  · left; rw [h]; exact zero_speed
  · right; rw [h]; exact zero_speed

def ray (a : Carrier pt) : Carrier disk := (actual pt).symm ⟨0,a⟩

theorem ray_speed (a : Carrier pt) : (actual pt (ray a)).snd = a :=
  congrArg TrivSqZeroExt.snd ((actual pt).apply_symm_apply (⟨0,a⟩ : DualNumber (Carrier pt)))

theorem ray_base (a : Carrier pt) : ringMap (dualZero pt) (ray a) = 0 := by
  refine (dualZero_actual pt _).trans ?_
  change (actual pt (ray a)).fst = 0
  exact congrArg TrivSqZeroExt.fst ((actual pt).apply_symm_apply (⟨0,a⟩ : DualNumber (Carrier pt)))

def horizontal (a : Carrier pt) : Arc wedge :=
  ⟨(ray a,0),(branches _).mpr (.inr rfl)⟩

def vertical (a : Carrier pt) : Arc wedge :=
  ⟨(0,ray a),(branches _).mpr (.inl rfl)⟩

theorem based (a b : Carrier pt) :
    origin (F := wedge) (horizontal a) = origin (F := wedge) (vertical b) := by
  apply Subtype.ext
  have z := (smoothMap (dualZero pt)).toAlgHom.map_zero
  exact Prod.ext ((ray_base a).trans z.symm) (z.trans (ray_base b).symm)

theorem no_sum (a b : Carrier pt) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ∃ s : Arc wedge, ∀ f : wedge ⟶ line,
      evaluate f s = evaluate f (horizontal a) + evaluate f (vertical b) := by
  rintro ⟨s,h⟩
  rcases either_zero s with e|e
  · have u := e.symm.trans (h x)
    change 0 = (actual pt (ray a)).snd + (actual pt 0).snd at u
    rw [ray_speed,zero_speed,add_zero] at u
    exact ha u.symm
  · have u := e.symm.trans (h y)
    change 0 = (actual pt 0).snd + (actual pt (ray b)).snd at u
    rw [ray_speed,zero_speed,zero_add] at u
    exact hb u.symm


abbrev unitDiagram (F : Sheaf SmoothOpenSite.topology Type) :=
  SheafGroupoid.Discrete.operations F

def asSection {F : Sheaf SmoothOpenSite.topology Type} (s : Arc F) :
    (unitDiagram F).Section (atStage disk) := ⟨s⟩

/-- A comparison up to isomorphism suffices to force the scalar speed. -/
theorem no_iso_sum (a b : Carrier pt) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ∃ s : (unitDiagram wedge).Section (atStage disk),
      ∀ f : wedge ⟶ line, ∃ t : Arc line,
        Nonempty (asSection (F := line) (f.hom.app _ s.val) ≅ asSection (F := line) t) ∧
        (actual pt t).snd = evaluate f (horizontal a) + evaluate f (vertical b) := by
  rintro ⟨s,h⟩
  refine no_sum a b ha hb ⟨s.val,fun f => ?_⟩
  obtain ⟨t,⟨e⟩,ht⟩ := h f
  have eq : f.hom.app (atStage disk) s.val = t :=
    congrArg (fun p => p.val) (SheafGroupoid.Discrete.section_eq line e.hom)
  unfold evaluate
  rw [eq]
  exact ht

end Orbifolds.Axes
