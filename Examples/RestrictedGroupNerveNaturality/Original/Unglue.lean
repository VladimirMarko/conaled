import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section Comparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedUnglue
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
private theorem unglueLine_heq {Θ : Context.{u}}
    (a b : raisedContext Θ ⟶ smallFamilyCodes.{u}) (f : decode a ⟶ decode b)
    (E D : HomotopyEquivalence f) (h : E = D) :
    HEq (Univalence.unglueLine a b f E) (Univalence.unglueLine a b f D) := by cases h; rfl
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
    (z : (liftedDecode (code (uaLine a b f E))).obj ((liftSub (interval Γ) σ).mapElements.obj x))
    (w : (liftedDecode (code (uaLine (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)))).obj x)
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
  have hA : reindex (liftedDecode (code (uaLine a b f E))) (liftSub (interval Γ) σ) =
      liftedDecode (code (uaLine (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ))) :=
    congrArg (fun t => liftedDecode (code t)) (uaLine_reindex a b f E σ)
  apply nat_heq hA rfl
  intro x z w h
  exact unglueValue_reindex a b f E σ x z w h
end SquareKit.Cubical.Presheaf.SeedUnglue
namespace SquareKit.Cubical.Presheaf.SeedComparison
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
    (hab : HEq (a.reindex σ) b) :
    HEq ((IntervalTransport.forward (NativeDecode.filling c) (𝟙 Γ) a).reindex (liftSub (interval Γ) σ))
      (IntervalTransport.forward (NativeDecode.filling d) (𝟙 Δ) b) := by
  subst d
  cases eq_of_heq hab
  exact heq_of_eq (IntervalTransport.forward_reindex (NativeDecode.filling c)
    (NativeDecode.filling_lawful c) (𝟙 Γ) a σ).symm
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f) (x : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def uaInitial := x.convert (decode_zero (ua a b f E)).symm
noncomputable def uaForward := IntervalTransport.forward (NativeDecode.filling (codeOfPath (ua a b f E)))
  (𝟙 Γ) (uaInitial a b f E x)
theorem uaCode_reindex : liftSub (interval Γ) σ ≫ codeOfPath (ua a b f E) =
    codeOfPath (ua (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)) :=
  (codeOfPath_reindexPath (ua a b f E) σ).symm.trans (congrArg codeOfPath (ua_reindex a b f E σ))
theorem uaInitial_reindex :
    HEq ((uaInitial a b f E x).reindex σ)
      (uaInitial (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (x.reindex σ)) := by
  have hA := congrArg (fun c => reindex (liftedDecode c) (endpointSub Δ false)) (uaCode_reindex a b f E σ)
  apply term_heq hA
  intro y
  exact (Term.convert_val_heq _ x (σ.mapElements.obj y)).trans (Term.convert_val_heq _ (x.reindex σ) y).symm
theorem uaForward_reindex :
    HEq ((uaForward a b f E x).reindex (liftSub (interval Γ) σ))
      (uaForward (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (x.reindex σ)) :=
  forward_code_heq _ _ σ (uaCode_reindex a b f E σ) _ _ (uaInitial_reindex a b f E x σ)
private theorem val_heq {Ξ : Context.{u+1}} {A B : Family Ξ} (h : A = B) (s : Term A) (t : Term B) (hs : HEq s t) (x : Ξ.Elements) : HEq (s.val x) (t.val x) := by
  cases h
  cases hs
  rfl
private theorem map_convert {Ξ : Context.{u+1}} {A B : Family Ξ} (h : A = B) (x : Term A) : Term.map (eqToHom h) x = x.convert h := by cases h; rfl
theorem uaComparison_body : pathApp (uaComparison a b f E x) =
    Term.map (unglue a b f E) (uaForward a b f E x) := by
  simp only [uaComparison, IntervalTransport.mapLineComparisonTo, IntervalTransport.mapLineComparison, pathApp_lam, uaForward, uaInitial, map_convert]
theorem uaComparison_body_reindex :
    pathApp (uaComparison (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (x.reindex σ)) =
      (pathApp (uaComparison a b f E x)).reindex (liftSub (interval Γ) σ) := by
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
      ((pathApp (uaMapHomotopy a b f E)).reindex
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
end SquareKit.Cubical.Presheaf.SeedComparison

end Comparison
