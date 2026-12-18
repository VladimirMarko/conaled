import Applications.Orbifolds.TangentTests
import Examples.VerticalFamilies

/-! Restriction on presented targets and a cubic on the line. -/
noncomputable section
namespace Examples.TangentStages
open CategoryTheory SquareKit SmoothAlgebra SmoothPresentationSite
open Orbifolds.TangentStages Orbifolds.ProbeTangent
attribute [local instance] DualExtension.smoothStructure Orbifolds.VerticalFamilies.planeStructure

def includeCode : Code ⥤ Alg where
  obj A := ⟨Carrier A⟩
  map f := f

def presented (A : Code) : Ambient :=
  ⟨points (includeCode.obj A),represented _⟩

def restrict (A : Code) : (opOpEquivalence Code).functor ⋙ includeCode ⋙ (presented A).obj ≅ (rep A).obj :=
  NatIso.ofComponents (fun B => { hom := ↾(fun f : A ⟶ B.unop.unop => f.op),
                                   inv := ↾(fun f => f.unop) }) (fun _ => rfl)

abbrev line : Ambient := ⟨underlying,fun _ h => h⟩
def triple := (axes 3).obj line

def cube : line ⟶ line :=
  ObjectProperty.homMk {
    app R := ↾(fun x : R.Carrier => x*x*x)
    naturality := by
      intro A B f
      ext x
      change A.Carrier at x
      change hom f x * hom f x * hom f x = hom f ((x : A.Carrier)*x*x)
      rw [Hom.map_mul,Hom.map_mul] }

abbrev real : Alg := ⟨ℝ⟩

theorem mixed (z : DualNumber (DualNumber ℝ)) :
    (((tangent.map (tangent.map cube)).hom.app real z).snd).snd =
      3 * z.fst.fst^2 * z.snd.snd + 6 * z.fst.fst * z.snd.fst * z.fst.snd := by
  change (z*z*z).snd.snd = _
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_add,smul_eq_mul,op_smul_eq_mul]
  ring

theorem three_velocities (P : Space) (x : P ⟶ underlying)
    (v : Fin 3 → (P ⟶ D ⋙ underlying))
    (h : ∀ R z i, ((v i).app R z).fst = x.app R z) :
    ∃! b : P ⟶ W 3 ⋙ underlying, (∀ R z, (b.app R z).fst = x.app R z) ∧
      ∀ R z i, (b.app R z).snd i = ((v i).app R z).snd := by
  let a : ∀ i : Option (Fin 3), P ⟶ branch i ⋙ iter 0 ⋙ line.obj
    | none => x
    | some i => v i
  obtain ⟨b,hb,u⟩ := power_family P line 3 0 a h
  refine ⟨b,⟨fun R z => ConcreteCategory.congr_hom (NatTrans.congr_app (hb none) R) z,
    fun R z i => by
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (hb (some i)) R) z
      exact congrArg (fun t : DualNumber R.Carrier => t.snd) eq⟩,?_⟩
  intro t ht
  apply u
  rintro (_ | i)
  · ext R z
    exact ht.1 R z
  · ext R z
    exact TrivSqZeroExt.ext ((ht.1 R z).trans (h R z i).symm) (ht.2 R z i)

end Examples.TangentStages
