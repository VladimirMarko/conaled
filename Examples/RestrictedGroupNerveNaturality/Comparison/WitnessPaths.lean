import Examples.RestrictedGroupNerveRecovery

/-! Native paths between complete pointed equivalence witnesses. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.PointedWitnessPath
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} (s : Term A) (t : Term B) (f : A ⟶ B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (E D : HomotopyEquivalence f)
noncomputable def mapHomotopy := homogeneousRefl (Pointed.Correction.HomotopyCorrection.genericValue f)
noncomputable def line := EquivalencePaths.equivalenceLine f f (mapHomotopy f) FA hFA FB hFB E D
noncomputable def linePoint := Term.map
  (Functor.whiskerLeft (pair (projection (interval Γ)) (line f FA hFA FB hFB E D)).mapElements
    (genericEquivalence A B).1) (Term.reindex s (projection (interval Γ)))
theorem linePoint_eq : linePoint s f FA hFA FB hFB E D =
    Term.reindex (Term.map f s) (projection (interval Γ)) := by
  apply Term.ext
  intro x
  change f.app _ _ = f.app _ _
  congr 1
variable (P : Term (homogeneousPath B (Term.map f s) t))
noncomputable def fieldIso :=
  preservesReindexIso .carrier (genericEquivalence A B).1 (genericEquivalence A B).2.selectedInverse
    (reindexTerm .carrier s (projection (EquivalenceFamilies.equiv A B)))
    (reindexTerm .carrier t (projection (EquivalenceFamilies.equiv A B)))
    (pair (projection (interval Γ)) (line f FA hFA FB hFB E D)) ≪≫
  Pointed.endpointChangeIso (linePoint_eq s f FA hFA FB hFB E D) rfl
noncomputable def field := Term.map (fieldIso s t f FA hFA FB hFB E D).inv
  (homogeneousReindex P (projection (interval Γ)))
noncomputable def wholeLine := sigmaIntro
  (B := reindex (equivalenceFields .carrier s t)
    (liftSub (EquivalenceFamilies.equiv A B) (projection (interval Γ))))
  (line f FA hFA FB hFB E D) (field s t f FA hFA FB hFB E D P)
theorem wholeLine_eval {x y : (total (interval Γ)).Elements} (g : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((wholeLine s t f FA hFA FB hFB E D P).val x).2.val.val
      (extendHom (EquivalenceFamilies.equiv A B) ((projection (interval Γ)).mapElements.map g)
        ((line f FA hFA FB hFB E D).val x)) r =
      ((homogeneousReindex P (projection (interval Γ))).val x).val.val g r := by
  refine (Homotopy.homogeneous_eval_extend (A := EquivalenceFamilies.equiv A B) (B := B)
    ((projection (interval Γ)).mapElements.map g)
    ((line f FA hFA FB hFB E D).val x) ((line f FA hFA FB hFB E D).val y)
    ((line f FA hFA FB hFB E D).property g)
    ((wholeLine s t f FA hFA FB hFB E D P).val x).2.val r).trans ?_
  exact piInverseValue_map
    (A := interval (total (EquivalenceFamilies.equiv A B)))
    (B := intervalCoefficient (reindex B (projection (EquivalenceFamilies.equiv A B))))
    (pair (projection (interval Γ)) (line f FA hFA FB hFB E D)) _ g r
theorem wholeLine_zero : Term.reindex (wholeLine s t f FA hFA FB hFB E D P)
    (endpointSub Γ false) = Pointed.Correction.FullPointed.endpoint s t f E P := by
  apply Term.ext
  intro x
  apply Pointed.Correction.FullPointed.element_ext s t
  · exact congrArg (fun z => z.val x)
      (EquivalencePaths.equivalenceLine_zero f f (mapHomotopy f) FA hFA FB hFB E D)
  · intro y g r
    exact (wholeLine_eval s t f FA hFA FB hFB E D P
      ((endpointSub Γ false).mapElements.map g) r).trans
        (Pointed.Correction.FullPointed.endpoint_eval s t f E P g r).symm
theorem wholeLine_one : Term.reindex (wholeLine s t f FA hFA FB hFB E D P)
    (endpointSub Γ true) = Pointed.Correction.FullPointed.endpoint s t f D P := by
  apply Term.ext
  intro x
  apply Pointed.Correction.FullPointed.element_ext s t
  · exact congrArg (fun z => z.val x)
      (EquivalencePaths.equivalenceLine_one f f (mapHomotopy f) FA hFA FB hFB E D)
  · intro y g r
    exact (wholeLine_eval s t f FA hFA FB hFB E D P
      ((endpointSub Γ true).mapElements.map g) r).trans
        (Pointed.Correction.FullPointed.endpoint_eval s t f D P g r).symm
noncomputable def comparison := pathLam (wholeLine s t f FA hFA FB hFB E D P)
  (wholeLine_zero s t f FA hFA FB hFB E D P) (wholeLine_one s t f FA hFA FB hFB E D P)
end Examples.RestrictedGroupNerveComparison.PointedWitnessPath
end

section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.PointedWitnessPath
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} (s : Term A) (t : Term B) (f : A ⟶ B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (E D : HomotopyEquivalence f) (P : Term (homogeneousPath B (Term.map f s) t))
noncomputable def native : Term (homogeneousPath (equivalences .carrier s t)
    (Pointed.Correction.FullPointed.endpoint s t f E P)
    (Pointed.Correction.FullPointed.endpoint s t f D P)) :=
  comparison s t f FA hFA FB hFB E D P
end Examples.RestrictedGroupNerveComparison.PointedWitnessPath
end
