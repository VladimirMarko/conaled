import SquareKit.DoubleDescent
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Types.Basic

/-! Two commuting translations on the same torsor, with a parameter. -/
noncomputable section
namespace Examples.DoubleDescent
open CategoryTheory Limits SquareKit.DoubleDescent
variable (G X : Type) [CommGroup G]

abbrev shift : SingleObj G ⥤ Type where
  obj _ := G × X
  map g := ↾fun p => (g * p.1,p.2)
  map_id _ := by ext x <;> simp [SingleObj.id_as_one]
  map_comp g h := by ext x <;> simp [SingleObj.comp_as_mul,mul_assoc]

def both : SingleObj G ⥤ SingleObj G ⥤ Type where
  obj _ := shift G X
  map g := {
    app _ := ↾fun p => (g*p.1,p.2)
    naturality _ _ h := by apply ConcreteCategory.hom_ext; intro x; exact Prod.ext (mul_left_comm g h x.1) rfl }
  map_id _ := by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (one_mul x.1) rfl
  map_comp g h := by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (mul_assoc h g x.1) rfl

abbrev forgetLabel : Cocone (shift G X) where
  pt := X
  ι := { app _ := ↾Prod.snd }

def orbits : IsColimit (forgetLabel G X) where
  desc s := ↾fun x => s.ι.app PUnit.unit (1,x)
  fac s j := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g,x⟩
    have h := congrArg (fun u : G × X ⟶ s.pt => u (1,x)) (s.w (j := j) (j' := PUnit.unit) g)
    simpa [shift,forgetLabel] using h.symm
  uniq s m h := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun u : G × X ⟶ s.pt => u (1,x)) (h PUnit.unit)

def rows : DiagramOfCocones (both G X) where
  obj _ := forgetLabel G X
  map _ := { hom := 𝟙 X }

def resolution : Resolution (both G X) where
  rows := rows G X
  exactRows _ := orbits G X
  outer := { pt := X, ι := { app _ := 𝟙 X } }
  exactOuter := {
    desc s := s.ι.app PUnit.unit
    fac s j := by cases j; exact Category.id_comp _
    uniq s m h := (Category.id_comp m).symm.trans (h PUnit.unit) }

def swapped : Resolution (both G X).flip := resolution G X

theorem on_orbits (g : G) (x : X) :
    ((resolution G X).exchange (swapped G X)).hom x = x := by
  have h := (resolution G X).compare_leg (swapped G X) PUnit.unit PUnit.unit
  exact congrArg (fun u : G × X ⟶ X => u (g,x)) h

variable {X} {Y : Type}

def parameter (f : X → Y) : both G X ⟶ both G Y where
  app _ := {
    app _ := ↾fun p => (p.1,f p.2)
    naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

theorem substitute (f : X → Y) :
    (↾f) ≫ ((resolution G Y).exchange (swapped G Y)).hom =
      ((resolution G X).exchange (swapped G X)).hom ≫ (↾f) :=
  (resolution G X).natural (swapped G X) (resolution G Y) (swapped G Y)
    (parameter G f) (↾f) (↾f) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Dropping a label for the trivial action cannot compute the indicated quotient. -/
def collapse : Cocone ((Functor.const (SingleObj G)).obj (G × Unit : Type)) where
  pt := Unit
  ι := { app _ := ↾Prod.snd }

theorem collapse_not_colimit [Nontrivial G] : ¬ Nonempty (IsColimit (collapse G)) := by
  rintro ⟨h⟩
  let s : Cocone ((Functor.const (SingleObj G)).obj (G × Unit : Type)) :=
    ⟨G × Unit,𝟙 _⟩
  have e (g : G) : h.desc s () = (g,()) :=
    congrArg (fun u : G × Unit ⟶ G × Unit => u (g,())) (h.fac s PUnit.unit)
  obtain ⟨a,b,ne⟩ := exists_pair_ne G
  exact ne (congrArg Prod.fst ((e a).symm.trans (e b)))


open Opposite SquareKit SmoothOpenSite SmoothPresentationSite

theorem twice {F G : Siteᵒᵖ ⥤ Type} (u : F ⟶ G)
    [Presheaf.IsLocallySurjective SmoothOpenSite.topology u] :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology
      (Functor.whiskerLeft dualStages (Functor.whiskerLeft dualStages u)) := by
  let _ := dual_local u
  exact dual_local _
end Examples.DoubleDescent
