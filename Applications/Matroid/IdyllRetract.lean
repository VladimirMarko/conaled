import Applications.Matroid.BandPresentation
import Mathlib.Algebra.GroupWithZero.InjSurj
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # Splitting an idempotent coefficient map on an idyll -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients.IdyllRetract
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] (e : Hom F F)

/-- Fixed elements carry the induced null sums, including long ones. -/
def Fixed := {x : F // e x = x}

namespace Fixed
variable {e}

def val (a : Fixed e) : F := Subtype.val a

theorem fixed (a : Fixed e) : e a.val = a.val := Subtype.property a

theorem injective : Function.Injective (val (e := e)) := fun _ _ h ↦ Subtype.ext h

instance : Zero (Fixed e) := ⟨⟨0,e.map_zero⟩⟩
instance : One (Fixed e) := ⟨⟨1,e.map_one⟩⟩
instance : Mul (Fixed e) := ⟨fun a b ↦ ⟨a.val * b.val,by rw [Hom.map_mul,a.fixed,b.fixed]⟩⟩
instance : Inv (Fixed e) := ⟨fun a ↦ ⟨a.val⁻¹,by rw [map_inv₀,a.fixed]⟩⟩
instance : Div (Fixed e) := ⟨fun a b ↦ ⟨a.val / b.val,by rw [map_div₀,a.fixed,b.fixed]⟩⟩
instance : Pow (Fixed e) ℕ := ⟨fun a n ↦ ⟨a.val ^ n,by rw [Hom.map_pow,a.fixed]⟩⟩
instance : Pow (Fixed e) ℤ := ⟨fun a n ↦ ⟨a.val ^ n,by rw [map_zpow₀,a.fixed]⟩⟩

instance : CommGroupWithZero (Fixed e) :=
  injective.commGroupWithZero val rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : NullRelation (Fixed e) := ⟨fun s ↦ IsNull (s.map val)⟩
end Fixed

def inclusion : Hom (Fixed e) F where
  toFun := Fixed.val
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_null h := h

theorem null_iff (s : Multiset (Fixed e)) :
    IsNull s ↔ IsNull (s.map (inclusion e)) := Iff.rfl

instance [Band F] : Band (Fixed e) where
  empty := by rw [null_iff,Multiset.map_zero]; exact null_empty
  zero_cons s := by rw [null_iff,null_iff e s,Multiset.map_cons,Hom.map_zero,null_zero_cons]
  add := by
    intro s t hs ht
    rw [null_iff,Multiset.map_add]
    exact Band.add hs ht
  scale a := by
    intro s hs
    rw [null_iff,Multiset.map_map]
    simpa only [Multiset.map_map,Function.comp_def,Hom.map_mul] using
      Band.scale (inclusion e a) ((null_iff e s).mp hs)
  unique_partner a := by
    let b : Fixed e := ⟨Band.negative a.val,by rw [Hom.map_bandNegative,a.fixed]⟩
    refine ⟨b,?_,?_⟩
    · dsimp only
      rw [null_iff,Multiset.map_cons,Multiset.map_cons,Multiset.map_zero]
      exact Band.null_pair _
    intro c hc
    rw [null_iff,Multiset.map_cons,Multiset.map_cons,Multiset.map_zero] at hc
    exact Fixed.injective (Band.eq_negative hc)

instance [Band F] : Tract (Fixed e) := tractOfBand _

variable (he : ∀ x, e (e x) = e x)

private def toFixed (he : ∀ x, e (e x) = e x) (x : F) : Fixed e := ⟨e x,he x⟩

def project (he : ∀ x, e (e x) = e x) : Hom F (Fixed e) where
  toFun := toFixed e he
  map_zero' := Fixed.injective e.map_zero
  map_one' := Fixed.injective e.map_one
  map_mul' x y := Fixed.injective (e.map_mul x y)
  map_null := by
    intro s hs
    rw [null_iff,Multiset.map_map]
    exact e.map_null hs

theorem inclusion_project : (inclusion e).comp (project e he) = e := Hom.ext fun _ ↦ rfl

theorem project_inclusion : (project e he).comp (inclusion e) = Hom.id (Fixed e) :=
  Hom.ext fun a ↦ Fixed.injective a.fixed

end Applications.Matroid.Coefficients.IdyllRetract
