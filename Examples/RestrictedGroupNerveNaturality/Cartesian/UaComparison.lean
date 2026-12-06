import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityTriangle

/- MapLineBody -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (f' g' : reindex A σ ⟶ reindex B σ)
  (H' : Term (homogeneousPath (reindex (reindex B σ) (projection (reindex A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements f') (generic (reindex A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements g') (generic (reindex A σ)))))
theorem reindexedMapLine_body
    (h : Term.reindex (pathApp H) (liftSub (interval (total A)) (liftSub A σ)) = pathApp H') :
    EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
      (homogeneousReindex H (liftSub A σ)) = EquivalencePaths.mapLine f' g' H' := by
  apply Term.ext
  intro x
  apply PiElement.ext
  intro y k z
  exact congrArg (fun t => t.val (extendObj (interval (total (reindex A σ)))
    (extendObj (reindex A σ) y z) ((interval Δ).map k x.val.2))) h
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end

/- MapLineAlias -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
def rebuiltLine : Term (reindex (maps (reindex A σ) (reindex B σ)) (projection (interval Δ))) :=
  EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
    (homogeneousReindex H (liftSub A σ))
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end

/- MapLineHEq -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (A' B' : Family Δ) (hA : reindex A σ = A') (hB : reindex B σ = B')
  (f' g' : A' ⟶ B')
  (H' : Term (homogeneousPath (reindex B' (projection A'))
    (Term.map (Functor.whiskerLeft (projection A').mapElements f') (generic A'))
    (Term.map (Functor.whiskerLeft (projection A').mapElements g') (generic A'))))
include hA hB in
theorem reindexedMapLine_heq
    (h : HEq (Term.reindex (pathApp H) (liftSub (interval (total A)) (liftSub A σ))) (pathApp H')) :
    HEq (rebuiltLine σ f g H) (EquivalencePaths.mapLine f' g' H') := by
  cases hA
  cases hB
  exact heq_of_eq (reindexedMapLine_body σ f g H f' g' H' (eq_of_heq h))
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end

/- Unglue -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedUnglue
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem unglueLine_heq {Θ : Context.{u}}
    (a b : raisedContext Θ ⟶ smallFamilyCodes.{u}) (f : decode a ⟶ decode b)
    (E D : HomotopyEquivalence f) (h : E = D) :
    HEq (eqToHom (LocalFamily.decode_code_eq (NativeUa.line (decodedLocalFamily a) (decodedLocalFamily b) f E)) ≫ NativeUa.unglueLine (decodedLocalFamily a) (decodedLocalFamily b) f E)
      (eqToHom (LocalFamily.decode_code_eq (NativeUa.line (decodedLocalFamily a) (decodedLocalFamily b) f D)) ≫ NativeUa.unglueLine (decodedLocalFamily a) (decodedLocalFamily b) f D) := by cases h; rfl
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f) (σ : Δ ⟶ Γ)
theorem chartUnglue_comp {Θ : Context.{u}} (ρ : raisedContext Θ ⟶ Δ) :
    HEq (chartUnglue a b f E (ρ ≫ σ))
      (chartUnglue (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) ρ) :=
  unglueLine_heq _ _ _ _ _ (lowerChartEquivalence_comp a b f E σ ρ)
private theorem chartUnglue_heq {Θ : Context.{u}} (ρ τ : raisedContext Θ ⟶ Γ) (h : ρ = τ) :
    HEq (chartUnglue a b f E ρ) (chartUnglue a b f E τ) := by cases h; rfl
private theorem app_heq {Θ : Context.{u}} {A A' B B' : Family Θ}
    (hA : A = A') (hB : B = B') (f : A ⟶ B) (g : A' ⟶ B') (h : HEq f g)
    (x : Θ.Elements) (z : A.obj x) (w : A'.obj x) (hz : HEq z w) :
    HEq (f.app x z) (g.app x w) := by cases hA; cases hB; cases h; cases hz; rfl
private theorem up_heq {A B : Type u} {x : A} {y : B} (h : HEq x y) : HEq (ULift.up.{u+1} x) (ULift.up.{u+1} y) := by cases h; rfl
private theorem down_heq {A B : Type u} (hAB : A = B) {x : ULift.{u+1} A} {y : ULift.{u+1} B} (h : HEq x y) : HEq x.down y.down := by
  cases hAB
  exact heq_of_eq (congrArg ULift.down (eq_of_heq h))
theorem unglueValue_reindex (x : (total (interval Δ)).Elements)
    (z : (liftedDecode (code (coherentLine a b f E))).obj ((liftSub (interval Γ) σ).mapElements.obj x))
    (w : (liftedDecode (code (coherentLine (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)))).obj x)
    (hzw : HEq z w) :
    HEq (unglueValue a b f E ((liftSub (interval Γ) σ).mapElements.obj x) z)
      (unglueValue (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) x w) := by
  let y := (liftSub (interval Γ) σ).mapElements.obj x
  have hc := chart_substitution σ (intervalBase x)
  have hg := (chartUnglue_heq a b f E _ _ hc).trans (chartUnglue_comp a b f E σ (chart (intervalBase x)))
  have hA := congrArg decode ((congrArg (SmallUniverse.NativeUnivalence.chartCode a b f E) hc).trans
    (chartCode_comp a b f E σ (chart (intervalBase x))))
  have hB := congrArg (fun t => reindex (decode (t ≫ b)) (projection (interval (representable.{u} x.obj.unop)))) hc
  have hd : HEq z.down w.down := down_heq (congrArg (fun C => C.obj (smallPoint x)) hA) hzw
  have hv := app_heq hA hB _ _ hg (smallPoint x) z.down w.down hd
  exact (cast_heq _ _).trans ((up_heq hv).trans (cast_heq _ _).symm)
private theorem nat_heq {Θ : Context.{u+1}} {A A' B B' : Family Θ}
    (hA : A = A') (hB : B = B') (f : A ⟶ B) (g : A' ⟶ B')
    (h : ∀ x z w, HEq z w → HEq (f.app x z) (g.app x w)) : HEq f g := by
  cases hA
  cases hB
  apply heq_of_eq
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro z
  exact eq_of_heq (h x z z HEq.rfl)
theorem unglue_reindex :
    HEq (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements (unglue a b f E))
      (unglue (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)) := by
  have hA : reindex (liftedDecode (code (coherentLine a b f E))) (liftSub (interval Γ) σ) =
      liftedDecode (code (coherentLine (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ))) :=
    congrArg (fun t => liftedDecode (code t)) (coherentLine_reindex a b f E σ)
  apply nat_heq hA rfl
  intro x z w h
  exact unglueValue_reindex a b f E σ x z w h
end SquareKit.Cubical.Cartesian.SeedUnglue
end

/- UaComparisonNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.SeedComparison
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem term_heq {Γ : Context.{u+1}} {A B : Family Γ} (h : A = B) (s : Term A) (t : Term B)
    (hv : ∀ x, HEq (s.val x) (t.val x)) : HEq s t := by
  cases h
  exact heq_of_eq (Term.ext (fun x => eq_of_heq (hv x)))
theorem forward_code_heq {Γ Δ : Context.{u+1}}
    (c : total (interval Γ) ⟶ smallFamilyCodes.{u}) (d : total (interval Δ) ⟶ smallFamilyCodes.{u})
    (σ : Δ ⟶ Γ) (hc : liftSub (interval Γ) σ ≫ c = d)
    (a : Term (reindex (liftedDecode c) (endpointSub Γ false)))
    (b : Term (reindex (liftedDecode d) (endpointSub Δ false)))
    (hab : HEq (Term.reindex a σ) b) :
    HEq (Term.reindex (IntervalTransport.line (NativeDecode.filling c) (endpoint Γ false) (𝟙 Γ) a) (liftSub (interval Γ) σ))
      (IntervalTransport.line (NativeDecode.filling d) (endpoint Δ false) (𝟙 Δ) b) := by
  subst d
  cases eq_of_heq hab
  exact heq_of_eq (IntervalTransport.line_reindex (NativeDecode.filling c)
    (NativeDecode.filling_lawful c) (endpoint Γ false) (𝟙 Γ) a σ).symm
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f) (x : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def uaInitial := Term.convert (decode_zero (ua a b f E)).symm x
noncomputable def uaForward := IntervalTransport.line (NativeDecode.filling (codeOfPath (ua a b f E))) (endpoint Γ false)
  (𝟙 Γ) (uaInitial a b f E x)
theorem uaCode_reindex : liftSub (interval Γ) σ ≫ codeOfPath (ua a b f E) =
    codeOfPath (ua (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)) :=
  (codeOfPath_reindexPath (ua a b f E) σ).symm.trans (congrArg codeOfPath (ua_reindex a b f E σ))
theorem uaInitial_reindex :
    HEq (Term.reindex (uaInitial a b f E x) σ)
      (uaInitial (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex x σ)) := by
  have hA := congrArg (fun c => reindex (liftedDecode c) (endpointSub Δ false)) (uaCode_reindex a b f E σ)
  apply term_heq hA
  intro y
  exact (Term.convert_val_heq _ x (σ.mapElements.obj y)).trans (Term.convert_val_heq _ (Term.reindex x σ) y).symm
theorem uaForward_reindex :
    HEq (Term.reindex (uaForward a b f E x) (liftSub (interval Γ) σ))
      (uaForward (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex x σ)) :=
  forward_code_heq _ _ σ (uaCode_reindex a b f E σ) _ _ (uaInitial_reindex a b f E x σ)
private theorem val_heq {Ξ : Context.{u+1}} {A B : Family Ξ} (h : A = B) (s : Term A) (t : Term B) (hs : HEq s t) (x : Ξ.Elements) : HEq (s.val x) (t.val x) := by
  cases h
  cases hs
  rfl
private theorem map_convert {Ξ : Context.{u+1}} {A B : Family Ξ} (h : A = B) (x : Term A) : Term.map (eqToHom h) x = Term.convert h x := by cases h; rfl
theorem uaComparison_body : pathApp (uaComparison a b f E x) =
    Term.map (unglue a b f E) (uaForward a b f E x) := by
  simp only [uaComparison, IntervalTransport.mapLineComparisonTo, IntervalTransport.mapLineComparison, pathApp_lam, uaForward, uaInitial, map_convert]
theorem uaComparison_body_reindex :
    pathApp (uaComparison (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex x σ)) =
      Term.reindex (pathApp (uaComparison a b f E x)) (liftSub (interval Γ) σ) := by
  rw [uaComparison_body, uaComparison_body]
  apply Term.ext
  intro y
  apply eq_of_heq
  apply HEq.symm
  apply SeedUnglue.unglueValue_reindex a b f E σ y
  exact val_heq (congrArg liftedDecode (uaCode_reindex a b f E σ)) _ _ (uaForward_reindex a b f E x σ) y
attribute [local irreducible] uaMapHomotopy pathToMap uaComparison ua unglue NativeDecode.filling
theorem uaMapHomotopy_body : pathApp (uaMapHomotopy a b f E) =
    pathApp (uaComparison (projection (liftedDecode a) ≫ a) (projection (liftedDecode a) ≫ b)
      (Functor.whiskerLeft (projection (liftedDecode a)).mapElements f)
      (E.reindex (projection (liftedDecode a))) (generic (liftedDecode a))) :=
  by unfold uaMapHomotopy; exact pathApp_lam _ _ _
theorem uaMapHomotopy_body_reindex :
    HEq (pathApp (uaMapHomotopy (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)))
      (Term.reindex (pathApp (uaMapHomotopy a b f E))
        (liftSub (interval (total (liftedDecode a))) (liftSub (liftedDecode a) σ))) := by
  rw [uaMapHomotopy_body, uaMapHomotopy_body]
  let π := projection (liftedDecode a)
  let π' := projection (liftedDecode (σ ≫ a))
  let δ := liftSub (liftedDecode a) σ
  have hE : (E.reindex π).reindex δ = (E.reindex σ).reindex π' :=
    (E.reindex_comp π δ).trans (E.reindex_comp σ π').symm
  have h := uaComparison_body_reindex (π ≫ a) (π ≫ b)
    (Functor.whiskerLeft π.mapElements f) (E.reindex π) (generic (liftedDecode a)) δ
  rw [hE] at h
  exact heq_of_eq h
theorem uaMapHomotopy_reindex :
    HEq (homogeneousReindex (uaMapHomotopy a b f E) (liftSub (liftedDecode a) σ))
      (uaMapHomotopy (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)) := by
  apply heq_of_pathApp_eq
  exact (eq_of_heq (uaMapHomotopy_body_reindex a b f E σ)).symm
end SquareKit.Cubical.Cartesian.SeedComparison
end

/- RightUaEqRecords -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
noncomputable def pathRecord {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}} (p : Term (paths a b)) :
    Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f := ⟨pathToMap p, pathToEquivalence p⟩
noncomputable def finish := pathRecord (ua a b e.1 e.2)
theorem finish_reindex : RecoveryEquivalenceWitness.reindexRecord (finish a b e) σ =
    finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ) := by
  have h : RecoveryEquivalenceWitness.reindexRecord (finish a b e) σ = pathRecord (reindexPath (ua a b e.1 e.2) σ) :=
    Sigma.ext (pathToMap_reindex (ua a b e.1 e.2) σ) (pathToEquivalence_reindex (ua a b e.1 e.2) σ)
  exact h.trans (congrArg pathRecord (ua_reindex a b e.1 e.2 σ))
attribute [local irreducible] EquivalencePaths.ofHomotopy SeedEquivalencePaths.rebuiltOfHomotopy uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
noncomputable def fresh := EquivalencePaths.ofHomotopy e.1 (finish a b e).1
  (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
  (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2
noncomputable def restricted : Term (homogeneousPath (equiv (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))
    (equivSections _ _ ⟨(RecoveryEquivalenceWitness.reindexRecord e σ).1, (RecoveryEquivalenceWitness.reindexRecord e σ).2⟩)
    (equivSections _ _ ⟨(finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1, (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).2⟩)) :=
  retag (SeedEquivalencePaths.reindexedOfHomotopy σ e.1 (finish a b e).1
    (uaMapHomotopy a b e.1 e.2) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2)
    rfl (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) (finish_reindex a b e σ))
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RecordHomotopy -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence
noncomputable def recordHomotopy : Term (homogeneousPath (reindex (liftedDecode b) (projection (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements e.1) (generic (liftedDecode a)))
    (Term.map (Functor.whiskerLeft (projection (liftedDecode a)).mapElements (finish a b e).1) (generic (liftedDecode a)))) :=
  uaMapHomotopy a b e.1 e.2
theorem recordHomotopy_body_reindex :
    Term.reindex (pathApp (recordHomotopy a b e))
      (liftSub (interval (total (liftedDecode a))) (liftSub (liftedDecode a) σ)) =
    pathApp (recordHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)) :=
  (eq_of_heq (SeedComparison.uaMapHomotopy_body_reindex a b e.1 e.2 σ)).symm
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- DecodeFamilyEq -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
theorem decodeFamily_reindex : reindex (liftedDecode a) σ = liftedDecode (σ ≫ a) := rfl
noncomputable def decodeFamilyIso : reindex (liftedDecode a) σ ≅ liftedDecode (σ ≫ a) := eqToIso (decodeFamily_reindex a σ)
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- HomotopyReindexInput -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
def reindexedHomotopy : Term (homogeneousPath (reindex (reindex B σ) (projection (reindex A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements (Functor.whiskerLeft σ.mapElements f)) (generic (reindex A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements (Functor.whiskerLeft σ.mapElements g)) (generic (reindex A σ)))) :=
  homogeneousReindex H (liftSub A σ)
theorem reindexedHomotopy_body : pathApp (reindexedHomotopy σ f g H) =
    Term.reindex (pathApp H) (liftSub (interval (total A)) (liftSub A σ)) := rfl
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end

/- GenericReindexComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.GenericEquivalencePathReindex
open CategoryTheory EquivalenceFamilies SeedActualPrefix
universe u

theorem mapLine_congr {Ξ : Context.{u}} {A B : Family Ξ}
    {f f' g g' : A ⟶ B} (hf : f = f') (hg : g = g')
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
    (H' : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f') (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g') (generic A))))
    (hH : HEq H H') : EquivalencePaths.mapLine f g H = EquivalencePaths.mapLine f' g' H' := by
  cases hf
  cases hg
  cases eq_of_heq hH
  rfl

end SquareKit.Cubical.Cartesian.GenericEquivalencePathReindex
end

/- MapLineNative -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] recordHomotopy EquivalencePaths.mapLine uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
 theorem mapLine_native_reindex :
    HEq (SeedEquivalencePaths.rebuiltLine σ e.1 (finish a b e).1 (recordHomotopy a b e))
      (EquivalencePaths.mapLine (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ b)) (RecoveryEquivalenceWitness.reindexRecord e σ).1
        (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
        (recordHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))) :=
  SeedEquivalencePaths.reindexedMapLine_heq (Γ := Γ) (Δ := Δ) (A := liftedDecode a) (B := liftedDecode b)
    σ e.1 (finish a b e).1 (recordHomotopy a b e)
    (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)) (decodeFamily_reindex a σ) (decodeFamily_reindex b σ)
    (RecoveryEquivalenceWitness.reindexRecord e σ).1
    (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
    (recordHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))
    (heq_of_eq (recordHomotopy_body_reindex a b e σ))
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- RestrictedProjectionBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaMapHomotopy pathToMap pathToEquivalence EquivalencePaths.ofHomotopy
theorem restricted_project_raw_heq :
    HEq (pathApp (homogeneousPathMap
      (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))))
      (restricted a b e σ)))
    (pathApp (homogeneousPathMap
      (PropositionExtension.first (isEquiv (universalMap (reindex (liftedDecode a) σ) (reindex (liftedDecode b) σ))))
      (SeedEquivalencePaths.reindexedOfHomotopy σ e.1 (finish a b e).1
        (recordHomotopy a b e) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
        (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2))) := by
  unfold recordHomotopy
  unfold restricted retag
  simp only [homogeneousPathMap, pathApp_lam]
  rfl
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end

/- MapLineAliasBridge -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
theorem rebuiltLine_heq : @HEq
    (Term (intervalCoefficient (maps (reindex A σ) (reindex B σ))))
    (EquivalencePaths.mapLine (A := σ.mapElements ⋙ A) (B := σ.mapElements ⋙ B) (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
      (homogeneousReindex H (liftSub A σ)))
    (Term (reindex (maps (reindex A σ) (reindex B σ)) (projection (interval Δ))))
    (rebuiltLine σ f g H) := HEq.rfl
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
namespace SquareKit.Cubical.Cartesian.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
theorem reindexed_project_rebuilt_heq : HEq
  (pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
    (reindexedOfHomotopy σ f g H F hF G hG Ef Eg)))
  (rebuiltLine σ f g H) :=
  (heq_of_eq (reindexedOfHomotopy_project_body σ f g H F hF G hG Ef Eg)).trans
    (rebuiltLine_heq σ f g H)
end SquareKit.Cubical.Cartesian.SeedEquivalencePaths
end

/- RightUaEqProjection -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryUaEq
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence SeedActualPrefix
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (e : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
attribute [local irreducible] recordHomotopy EquivalencePaths.mapLine uaMapHomotopy pathToMap pathToEquivalence HomotopyEquivalence.reindex
attribute [local semireducible] recordHomotopy
attribute [local irreducible] fresh restricted SeedEquivalencePaths.reindexedOfHomotopy EquivalencePaths.ofHomotopy
 theorem restricted_project_heq :
    HEq (pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))))
      (restricted a b e σ)))
    (EquivalencePaths.mapLine (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ b)) (RecoveryEquivalenceWitness.reindexRecord e σ).1
      (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
      (recordHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))) := by
  exact (restricted_project_raw_heq a b e σ).trans
    ((SeedEquivalencePaths.reindexed_project_rebuilt_heq σ e.1 (finish a b e).1
      (recordHomotopy a b e) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2).trans
      (mapLine_native_reindex a b e σ))
 theorem restricted_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode (σ ≫ a)) (liftedDecode (σ ≫ b)))))
      (restricted a b e σ)) =
    EquivalencePaths.mapLine (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ b)) (RecoveryEquivalenceWitness.reindexRecord e σ).1
      (finish (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)).1
      (recordHomotopy (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ)) := eq_of_heq (restricted_project_heq a b e σ)
 theorem fresh_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (liftedDecode a) (liftedDecode b))))
      (fresh a b e)) = EquivalencePaths.mapLine e.1 (finish a b e).1 (recordHomotopy a b e) := by
  unfold fresh
  exact SeedEquivalencePaths.ofHomotopy_project_body e.1 (finish a b e).1
    (recordHomotopy a b e) (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) e.2 (finish a b e).2
attribute [local irreducible] SeedEquivalencePaths.pathsOfEqualMapBodies
noncomputable def coherence : Term (homogeneousPath _ (restricted a b e σ)
    (fresh (σ ≫ a) (σ ≫ b) (RecoveryEquivalenceWitness.reindexRecord e σ))) :=
  SeedEquivalencePaths.pathsOfEqualMapBodies (NativeDecode.filling (σ ≫ a)) (NativeDecode.filling_lawful (σ ≫ a))
    (NativeDecode.filling (σ ≫ b)) (NativeDecode.filling_lawful (σ ≫ b)) _ _ _ _
    ((restricted_project_body a b e σ).trans (fresh_project_body (σ ≫ a) (σ ≫ b)
      (RecoveryEquivalenceWitness.reindexRecord e σ)).symm)
end SquareKit.Cubical.Cartesian.RecoveryUaEq
end
