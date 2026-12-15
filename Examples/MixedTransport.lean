import Applications.Orbifolds.MixedTransport

/-! A nonlinear involution with a silent second factor. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MixedTransport
open CategoryTheory Opposite SquareKit SmoothAlgebra Orbifolds.MixedTransport
open SmoothOpenSite SheafActionQuotient
attribute [local instance] DualExtension.smoothStructure

abbrev Bit := Multiplicative (ZMod 2)
abbrev Labels := Bit × Bit
def flip : Labels := (Multiplicative.ofAdd 1,1)
def loop : Labels := (1,Multiplicative.ofAdd 1)

private def neg (x : Operation 2) := substitute multiplication ![constant 2 (-1), x]
private abbrev p : Fin 2 → Operation 2 := SmoothAlgebra.projection

def branch : Fin 2 → Operation 2 :=
  ![neg (p 0),substitute addition ![substitute multiplication ![p 0,p 0],neg (p 1)]]

private theorem involution (i : Fin 2) : substitute (branch i) branch = p i := by
  apply Subtype.ext
  funext x
  fin_cases i
  · change (-1 : ℝ) * (-1 * x 0) = x 0
    ring
  · change (-1 * x 0) * (-1 * x 0) + -1 * (x 0 * x 0 + -1 * x 1) = x 1
    ring

def exampleAction : Orbifolds.MixedTransport.Action Labels 2 where
  coord g := if g.1 = 1 then p else branch
  one _ := rfl
  mul g h i := by
    have t : ∀ x y : Bit, x*y = 1 ↔ (x = 1 ↔ y = 1) := by decide
    simp only [Prod.fst_mul,t]
    by_cases hg : g.1 = 1 <;> by_cases hh : h.1 = 1 <;> simp [hg,hh]
    all_goals first | rfl | exact (involution i).symm

theorem ineffective {A : Type} [CommRing A] [Algebra ℝ A] [Structure A] (z : Data A 2) :
    exampleAction.move loop z = z := exampleAction.move_one z

def input : Data ℝ 2 := ((0,![1,0]),(![1,0],![0,3]))

private theorem y {A : Type} [CommRing A] [Algebra ℝ A] [Structure A] (z : Fin 2 → A) :
    act (exampleAction.coord flip 1) z = z 0 * z 0 + -(z 1) := by
  change act (substitute addition ![substitute multiplication ![p 0,p 0],neg (p 1)]) z = _
  rw [Structure.substitute,Structure.addition]
  change act (substitute multiplication ![p 0,p 0]) z +
    act (substitute multiplication ![constant 2 (-1),p 1]) z = _
  rw [Structure.substitute,Structure.substitute,Structure.multiplication,Structure.multiplication]
  change act (p 0) z * act (p 0) z + act (constant 2 (-1)) z * act (p 1) z = _
  simp only [p,Structure.projection,Structure.constant,map_neg,map_one,neg_one_mul]

/-- The input mixed term contributes −3. Curvature contributes 2. -/
theorem nonlinear : (exampleAction.move flip input).2.2 1 = -1 := by
  change (DualExtension.operation (exampleAction.coord flip 1) (packData input)).snd.snd = _
  have hy := y (A := Orbifolds.MixedProbe.W) (packData input)
  change (@act Orbifolds.MixedProbe.W inferInstance inferInstance inferInstance 2 (exampleAction.coord flip 1) (packData input)).snd.snd = _
  rw [hy]
  change ((0:ℝ)*0 + 1*1 + (1*1 + 0*0)) + -3 = -1
  norm_num

theorem effective : exampleAction.move flip input ≠ input := by
  intro h
  have e := nonlinear
  rw [h] at e
  change (3 : ℝ) = -1 at e
  norm_num at e

abbrev space := Orbifolds.MixedTransport.Action.space 2
abbrev action := exampleAction.representation.action

def loopLabel (g : Labels) (hg : g.1 = 1) :
    {u : space ⟶ SheafTorsor.groupSheaf (locallyConstantGroup Labels) //
      action.onMap u (𝟙 space) = 𝟙 space} := by
  refine ⟨constantSection space g,?_⟩
  ext U z
  change exampleAction.representation.act U ((constantLabel Labels).app U g) z = z
  rw [SmoothConstantAction.Representation.act_constant]
  change exampleAction.move (A := SmoothPresentationSite.Carrier U.unop.unop) g z = z
  have he : exampleAction.coord g = exampleAction.coord 1 := by simp [exampleAction,hg]
  unfold Orbifolds.MixedTransport.Action.move
  rw [he]
  exact exampleAction.move_one _

theorem distinct :
    (chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm (loopLabel loop rfl) ≠
      (chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm (loopLabel 1 rfl) := by
  intro h
  have e := (chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm.injective h
  let P := SmoothPresentationSite.free 0
  let z : Data (SmoothPresentationSite.Carrier P) 2 := ((0,0),(0,0))
  have eq := congrArg (fun u : space ⟶ locallyConstantGroupSheaf Labels =>
    u.hom.app (op (op P)) z) (congrArg Subtype.val e)
  have he : loop = 1 := constantLabel_injective Labels P (𝟙 _) eq
  exact (by decide : loop ≠ 1) he

/-- Even after gluing on a display and forgetting the mixed term, two
different ineffective labels cannot give the same change of axes. -/
example (D : SplitSheaf.Ty space)
    [Presheaf.IsLocallySurjective SmoothOpenSite.topology (SplitSheaf.p D).hom] :
    exampleAction.restrictChange D (𝟙 space) (𝟙 space)
      ((exampleAction.changes D _ _).symm (loopLabel loop rfl)) ≠
    exampleAction.restrictChange D (𝟙 space) (𝟙 space)
      ((exampleAction.changes D _ _).symm (loopLabel 1 rfl)) := by
  intro h
  have eq := congrArg (fun t => (exampleAction.compatible _ _ t).val) h
  rw [exampleAction.restrictChange_label,exampleAction.restrictChange_label,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
  exact distinct (congrArg (chartArrowEquiv (a := action) (𝟙 space) (𝟙 space)).symm
    (Subtype.ext eq))

end Examples.MixedTransport
