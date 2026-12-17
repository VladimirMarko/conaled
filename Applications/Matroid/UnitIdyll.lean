import Applications.Matroid.Coefficients
import Mathlib.Algebra.GroupWithZero.WithZero

/-! # Units and zero with the induced finite null relations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients
open Band

/-- Adjoin a separate zero to the group of units. -/
def UnitIdyll (B : Type*) [CommMonoidWithZero B] := WithZero Bˣ

namespace UnitIdyll
variable {B C D : Type*} [CommMonoidWithZero B] [CommMonoidWithZero C] [CommMonoidWithZero D]

instance : CommGroupWithZero (UnitIdyll B) := inferInstanceAs (CommGroupWithZero (WithZero Bˣ))

def val (B : Type*) [CommMonoidWithZero B] : UnitIdyll B →*₀ B :=
  WithZero.lift' (Units.coeHom B)

theorem range_iff (b : B) : (∃ a, val B a = b) ↔ IsUnit b ∨ b = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact WithZero.cases_on (motive := fun x : UnitIdyll B ↦ IsUnit (val B x) ∨ val B x = 0)
      a (.inr rfl) (fun u ↦ .inl u.isUnit)
  rintro (⟨u,rfl⟩ | rfl)
  · exact ⟨(u : WithZero Bˣ),rfl⟩
  exact ⟨0,rfl⟩

theorem injective_iff : Function.Injective (val B) ↔ Nontrivial B := by
  constructor
  · intro h
    exact ⟨0,1,fun he ↦ zero_ne_one (h (by simpa using he))⟩
  intro h a b
  induction a using WithZero.cases_on <;> induction b using WithZero.cases_on
  · exact fun _ ↦ rfl
  · exact fun he ↦ False.elim ((Units.ne_zero _) he.symm)
  · exact fun he ↦ False.elim ((Units.ne_zero _) he)
  exact fun he ↦ congrArg (fun u : Bˣ ↦ (u : WithZero Bˣ)) (Units.ext he)

variable [NullRelation B] [NullRelation C] [NullRelation D]
instance : NullRelation (UnitIdyll B) where
  IsNull s := IsNull (s.map (val B))

def inclusion (B : Type*) [CommMonoidWithZero B] [NullRelation B] : Hom (UnitIdyll B) B where
  toMonoidWithZeroHom := val B
  map_null h := h

theorem null_iff (s : Multiset (UnitIdyll B)) :
    IsNull s ↔ IsNull (s.map (inclusion B)) := Iff.rfl

theorem injective [Nontrivial B] : Function.Injective (inclusion B) :=
  injective_iff.mpr inferInstance

instance [Band B] [Nontrivial B] : Band (UnitIdyll B) where
  empty := by rw [null_iff,Multiset.map_zero]; exact null_empty
  zero_cons s := by rw [null_iff,null_iff s,Multiset.map_cons,Hom.map_zero,null_zero_cons]
  add := by
    intro s t hs ht
    rw [null_iff,Multiset.map_add]
    exact Band.add hs ht
  scale a := by
    intro s hs
    rw [null_iff,Multiset.map_map]
    simpa only [Multiset.map_map,Function.comp_def,Hom.map_mul] using
      Band.scale (inclusion B a) ((null_iff s).mp hs)
  unique_partner a := by
    have hu : IsUnit (negative (1 : B)) :=
      ⟨⟨_,_,negative_one_mul_self,negative_one_mul_self⟩,rfl⟩
    obtain ⟨u,hu⟩ := (range_iff _).mpr (.inl hu)
    change inclusion B u = _ at hu
    refine ⟨a * u,?_,?_⟩
    · dsimp only
      rw [null_iff,Multiset.map_cons,Multiset.map_cons,Multiset.map_zero,Hom.map_mul,hu,
        ← negative_eq_mul]
      exact null_pair _
    intro b hb
    rw [null_iff,Multiset.map_cons,Multiset.map_cons,Multiset.map_zero] at hb
    apply injective
    rw [Hom.map_mul,hu,← negative_eq_mul]
    exact eq_negative hb

/-- For the trivial band the induced predicate makes even the singleton
one null, so cannot give an idyll. -/
theorem band_iff [Band B] : Band (UnitIdyll B) ↔ Nontrivial B := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  refine ⟨0,1,fun he ↦ one_ne_zero ((Band.null_singleton_iff _).mp ?_ : (1 : UnitIdyll B) = 0)⟩
  rw [null_iff,Multiset.map_cons,Multiset.map_zero,Hom.map_one,← he]
  exact null_zero

/-- Lift an element whose image is a unit or zero. -/
def lift (b : B) (hb : IsUnit b ∨ b = 0) : UnitIdyll B :=
  Classical.choose ((range_iff b).mpr hb)

@[simp] theorem inclusion_lift (b : B) (hb : IsUnit b ∨ b = 0) :
    inclusion B (lift b hb) = b := Classical.choose_spec ((range_iff b).mpr hb)

variable {F : Type*} [CommGroupWithZero F] [NullRelation F]

private theorem image (f : Hom F B) (x : F) : IsUnit (f x) ∨ f x = 0 := by
  by_cases hx : x = 0
  · exact .inr (hx ▸ f.map_zero)
  exact .inl ((isUnit_iff_ne_zero.mpr hx).map f.toMonoidWithZeroHom)

variable [Nontrivial B]

/-- The inclusion induces a bijection on maps from any multiplicative
group with zero equipped with a null relation. -/
def homEquiv : Hom F (UnitIdyll B) ≃ Hom F B where
  toFun f := (inclusion B).comp f
  invFun f :=
    { toFun := fun x ↦ lift (f x) (image f x)
      map_one' := injective (by simp)
      map_zero' := injective (by simp)
      map_mul' := fun a b ↦ injective (by simp)
      map_null := by
        intro s hs
        rw [null_iff,Multiset.map_map]
        simp only [Function.comp_def,inclusion_lift]
        exact f.map_null hs }
  left_inv f := Hom.ext fun x ↦ injective (inclusion_lift _ (image ((inclusion B).comp f) x))
  right_inv f := Hom.ext fun x ↦ inclusion_lift _ (image f x)

@[simp] theorem inclusion_factor (f : Hom F B) (x : F) :
    inclusion B (homEquiv.symm f x) = f x := inclusion_lift _ (image f x)

def map (f : Hom C B) : Hom (UnitIdyll C) (UnitIdyll B) :=
  homEquiv.symm (f.comp (inclusion C))

@[simp] theorem inclusion_map (f : Hom C B) (x : UnitIdyll C) :
    inclusion B (map f x) = f (inclusion C x) :=
  inclusion_factor (f.comp (inclusion C)) x

@[simp] theorem map_id : map (Hom.id B) = Hom.id (UnitIdyll B) := by
  apply Hom.ext
  intro x
  apply injective
  simp

theorem map_comp [Nontrivial C] (f : Hom C B) (g : Hom D C) :
    map (f.comp g) = (map f).comp (map g) := by
  apply Hom.ext
  intro x
  apply injective
  simp

theorem homEquiv_natural (f : Hom C B) (g : Hom F (UnitIdyll C)) :
    homEquiv ((map f).comp g) = f.comp ((inclusion C).comp g) :=
  Hom.ext fun x ↦ inclusion_map f (g x)

theorem factor_comp {G : Type*} [CommGroupWithZero G] [NullRelation G]
    (f : Hom F B) (g : Hom G F) :
    homEquiv.symm (f.comp g) = (homEquiv.symm f).comp g := by
  apply Hom.ext
  intro x
  apply injective
  simp

end UnitIdyll
end Applications.Matroid.Coefficients
