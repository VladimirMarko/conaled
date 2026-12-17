import Applications.Matroid.ShortNull
import Applications.Matroid.IdyllRetract

/-! # Short null sums and split inclusions -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients

theorem Hom.null_of_split {A B : Type*} [MulZeroOneClass A] [MulZeroOneClass B]
    [NullRelation A] [NullRelation B] (i : Hom A B) (p : Hom B A)
    (hp : p.comp i = Hom.id A) (t : Multiset A) : IsNull t ↔ IsNull (t.map i) := by
  refine ⟨i.map_null,fun h ↦ ?_⟩
  have hh : IsNull ((t.map i).map p) := p.map_null h
  rwa [Multiset.map_map,show p ∘ i = _root_.id from
    funext fun x ↦ congrArg (fun f : Hom A A ↦ f x) hp,Multiset.map_id] at hh

namespace ShortNull
variable {A B C : Type*} [CommGroupWithZero A] [NullRelation A] [Band A]
  [CommGroupWithZero B] [NullRelation B] [Band B]
  [CommGroupWithZero C] [NullRelation C] [Band C]

omit [Band A] [Band B] [Band C] in
theorem Preserves.comp {f : A →*₀ B} {g : B →*₀ C} (hg : Preserves g) (hf : Preserves f) :
    Preserves (g.comp f) := by
  intro t h hn
  have hu := hg (t.map f) (hf t h hn) ((nonzeroCount_map f (fun _ ↦ map_eq_zero f) t).trans_le hn)
  rw [Multiset.map_map] at hu
  exact hu

/-- Send a short relation to another short relation, retaining multiplicity. -/
def push (f : A →*₀ B) (hf : Preserves f) : Hom (ShortNull A) (ShortNull B) :=
  homEquiv.symm ⟨f,fun t ht hn ↦ Generated.short (hf t ht hn)
    ((nonzeroCount_map f (fun _ ↦ map_eq_zero f) t).trans_le hn)⟩

def map (f : Hom A B) : Hom (ShortNull A) (ShortNull B) :=
  push f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h)

@[simp] theorem map_id : map (Hom.id A) = Hom.id (ShortNull A) := rfl

omit [Band A] in
theorem map_comp (g : Hom B C) (f : Hom A B) : map (g.comp f) = (map g).comp (map f) := rfl

theorem forget_map (f : Hom A B) : (forget B).comp (map f) = f.comp (forget A) := rfl

/-- Ordinary generation commutes with restriction along a split inclusion.
Only the forward implication holds by functoriality alone. -/
theorem split_iff (i : Hom A B) (p : Hom B A) (hp : p.comp i = Hom.id A)
    (t : Multiset A) : Generated t ↔ Generated (t.map i) :=
  Hom.null_of_split (map i) (map p)
    ((map_comp p i).symm.trans ((congrArg map hp).trans map_id)) t

theorem fixed_iff (e : Hom A A) (he : ∀ x, e (e x) = e x)
    (t : Multiset (ShortNull (IdyllRetract.Fixed e))) :
    IsNull t ↔ IsNull (t.map (map (IdyllRetract.inclusion e))) :=
  split_iff _ (IdyllRetract.project e he) (IdyllRetract.project_inclusion e he) _

end ShortNull
end Applications.Matroid.Coefficients
