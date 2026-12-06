import Examples.RestrictedGroupNerveNaturality.Comparison.RecoveryTriangles

/-! Identification of all four boundaries of the left recovery square. -/

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
  (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)))
noncomputable def leftPasting := leftSquare G Γ q
theorem leftPasting_top : Cartesian.Term.reindex (leftPasting G Γ q)
    (Cartesian.endpointSub (Cartesian.total (Cartesian.interval (Cartesian.restrict (Presheaf.raisedContext Γ)))) true) =
    Cartesian.pathApp (mappedLeft G Γ q) :=
  NativeRecoverySquares.left_one .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (mappedLeft G Γ q)
theorem leftPasting_left : Cartesian.Term.reindex (leftPasting G Γ q)
    (Cartesian.intervalSub (Cartesian.endpointSub (Cartesian.restrict (Presheaf.raisedContext Γ)) false)) =
    Cartesian.pathApp (targetLeft G Γ (recoveredRecord G Γ
      (Presheaf.Term.map (StructuredPathComparison.sourceForward G Γ) q))) :=
  NativeRecoverySquares.left_left .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (mappedLeft G Γ q)
theorem leftPasting_right : Cartesian.Term.reindex (leftPasting G Γ q)
    (Cartesian.intervalSub (Cartesian.endpointSub (Cartesian.restrict (Presheaf.raisedContext Γ)) true)) =
    Cartesian.pathApp (targetLeft G Γ (Cartesian.Term.map (PointedRecordComparison.comparison G Γ)
      (Cartesian.restrictTerm q))) :=
  NativeRecoverySquares.left_right .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (mappedLeft G Γ q)
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.GenericRecoveryMap
open CategoryTheory SquareKit.Cubical
universe u
variable {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
    {C D E : Cartesian.Family (Cartesian.restrict Γ)}
theorem fromLeft_map_assoc (f : A ⟶ B) (g : B ⟶ A) (h : Cartesian.restrictFamily A ⟶ C)
    (k : C ⟶ D) (j : D ⟶ E) (q : Presheaf.Term A)
    (L : Presheaf.Term (Presheaf.homogeneousPath A (Presheaf.Term.map g (Presheaf.Term.map f q)) q)) :
    Cartesian.pathApp (Cartesian.homogeneousPathMap (k ≫ j) (fromLeft f g h q L)) =
      Cartesian.pathApp (Cartesian.homogeneousPathMap j (fromLeft f g (h ≫ k) q L)) := by
  apply Cartesian.Term.ext
  intro x
  rfl
end Examples.RestrictedGroupNerveComparison.GenericRecoveryMap
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
  (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)))
theorem leftPasting_bottom : Cartesian.Term.reindex (leftPasting G Γ q)
    (Cartesian.endpointSub (Cartesian.total (Cartesian.interval (Cartesian.restrict (Presheaf.raisedContext Γ)))) false) =
    Cartesian.pathApp (Cartesian.homogeneousPathMap (targetInverse G Γ) (StructuredPathComparison.forward G Γ q)) := by
  refine (NativeRecoverySquares.left_zero .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (mappedLeft G Γ q)).trans ?_
  exact GenericRecoveryMap.fromLeft_map_assoc
    (StructuredPathComparison.sourceForward G Γ) (sourceInverse G Γ)
    (PointedRecordComparison.comparison G Γ) (StructuredPathComparison.targetForward G Γ)
    (targetInverse G Γ) q
    (Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) q)
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end
