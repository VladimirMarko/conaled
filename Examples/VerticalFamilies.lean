import Applications.Orbifolds.TangentIteration
import Applications.Orbifolds.MixedProbe

/-! Three tests for vertical lift, including a nonzero base velocity. -/
noncomputable section
namespace Examples.VerticalFamilies
open CategoryTheory SquareKit SmoothAlgebra SmoothOpenArcs SmoothOpenSite
open Orbifolds VerticalFamilies ProbeTangent EuclideanOpen
attribute [local instance] DualExtension.smoothStructure

def line (v : ℝ) : Arc (freeAlgebra 1) ℝ := evaluate (fun _ => ⟨1,v⟩)

theorem line_apply (v : ℝ) (i : Fin 1) : line v (generator i) = ⟨1,v⟩ :=
  evaluate_generator (A := DualNumber ℝ) (fun _ : Fin 1 => ⟨1,v⟩) i

def pairAt (u w : ℝ) : Pairs (freeAlgebra 1) ℝ :=
  ⟨(line w,line u),by
    apply hom_ext_generators
    intro i
    change (line w (generator i)).fst = (line u (generator i)).fst
    rw [line_apply,line_apply]
    rfl⟩

theorem coefficient (u w : ℝ) :
    assemble (pairAt u w) (generator 0) = ⟨⟨1,u⟩,⟨0,w⟩⟩ := by
  rw [assemble_apply]
  change (⟨line u (generator 0),⟨0,(line w (generator 0)).snd⟩⟩ : MixedProbe.W) = _
  rw [line_apply,line_apply]
  rfl

theorem collision (u : ℝ) :
    let data := fun w => assemble (pairAt u w) (generator 0)
    data 0 ≠ data 1 ∧ MixedProbe.forget (data 0) = MixedProbe.forget (data 1) := by
  dsimp only
  rw [coefficient,coefficient]
  exact ⟨fun h => zero_ne_one (congrArg (fun z : MixedProbe.W => z.snd.snd) h),rfl⟩

theorem distinguishes :
    Vertical (assemble (pairAt 1 0)) ∧
      foot (assemble (pairAt 1 0)) ≠ projected (assemble (pairAt 1 0)) := by
  refine ⟨(classify _).property,fun e => (one_ne_zero : (1 : ℝ) ≠ 0) ?_⟩
  have h := congrArg (fun k : Arc (freeAlgebra 1) ℝ => (k (generator 0)).snd) e
  change (assemble (pairAt 1 0) (generator 0)).fst.snd =
    (assemble (pairAt 1 0) (generator 0)).snd.fst at h
  rw [coefficient] at h
  exact h

variable {R : Type} [CommRing R] [Algebra ℝ R] [Structure R]

/-- Open membership is checked once, at the common point. -/
def chart (U : Domain) (x : Hom (Localization.Principal U.defining) R)
    (u w : Fin U.dimension → R) :
    Pairs (Localization.Principal U.defining) R :=
  let c := localizationCoefficients (B := R) U.defining
  ⟨(c.symm (x,w),c.symm (x,u)),by
    exact (congrArg Prod.fst (c.apply_symm_apply (x,w))).trans
      (congrArg Prod.fst (c.apply_symm_apply (x,u))).symm⟩

theorem chart_factor (U : Domain) (x : Hom (Localization.Principal U.defining) R)
    (u w : Fin U.dimension → R) :
    let p := chart U x u w
    Vertical (assemble p) ∧ ∀ q, assemble q = assemble p → q = p :=
  ⟨(classify _).property,fun _ e => classify.injective (Subtype.ext e)⟩

open SmoothPresentationSite

theorem open_family (U : Domain) (X : Sheaf SmoothOpenSite.topology Type)
    (h : X ⟶ dualSheaf (dualSheaf (embedding.obj U)))
    (e : IsVertical h) :
    ∃! p : Family (Carrier (code U)) X,
      (represented (code U)).symm (familyLift p) = h := by
  obtain ⟨p,hp,huniq⟩ := unique_family _ ((read_vertical (code U) h).mp e)
  refine ⟨p,(Equiv.symm_apply_eq _).mpr hp,fun q eq => huniq q ?_⟩
  exact (Equiv.symm_apply_eq _).mp eq

theorem open_iterate (U : Domain) (X : Sheaf SmoothOpenSite.topology Type) (n : ℕ)
    (h : X ⟶ dualSheaf (dualSheaf (tangents (embedding.obj U) n))) (e : IsVertical h) :
    ∃! p : Family (Carrier (code U)) (tower X n),
      (moveTwo n).symm ((represented (code U)).symm (familyLift p)) = h :=
  target (code U) n h e

attribute [local instance] planeStructure

theorem open_sum (U : Domain) (x : Hom (Localization.Principal U.defining) R)
    (u v : Along x) :
    sumAxes.comp ((fiberPower x 2).symm ![u,v]).val = (plus u v).val :=
  add_map u v

example (x : Hom (freeAlgebra 1) R) (a b c : Along x) :
    let p := (fiberPower x 3).symm ![a,b,c]
    fiberPower x 3 p 2 = c := by
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

end Examples.VerticalFamilies
