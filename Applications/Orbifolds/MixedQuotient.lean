import SquareKit.SheafActionQuotientDescentBaseChange
import Applications.Orbifolds.MixedTransport
import SquareKit.SmoothQuotientProbe

/-! Comparison of the mixed coefficient quotient with families on two
independent infinitesimal lines, including all locally trivial torsors. -/
noncomputable section
namespace Orbifolds.MixedTransport.Action
open CategoryTheory Opposite SquareKit SmoothAlgebra SmoothConstantAction SmoothOpenSite
open SmoothGeometricKL SheafActionQuotient
open SmoothPresentationSite (Code Carrier dualToActual dualFromActual smoothMap Site)
attribute [local instance] DualExtension.smoothStructure
variable {G : Type} [Group G] {n : ℕ} (a : Action G n)
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
local notation "δ" => SmoothPresentationSite.dual

/-- The original action on the scalars at a singleDual stage. -/
def original : Representation G (scalarPower n) where
  map g := tuple (fun i => operation (a.coord g i))
  one := by
    ext U z
    funext i
    change act (A := Carrier U.unop.unop) (a.coord 1 i) z = z i
    rw [a.one]
    exact Structure.projection _ _
  mul g h := by
    ext U z
    funext i
    change act (A := Carrier U.unop.unop) (a.coord (g*h) i) z = _
    rw [a.mul]
    exact Structure.substitute _ _ _

private def singleDual (A : Code) : Carrier (δ A) ≃ DualNumber (Carrier A) where
  toFun := dualToActual A
  invFun := dualFromActual A
  left_inv x := congrArg (fun k : Hom (Carrier (δ A)) (Carrier (δ A)) => k x)
    (SmoothPresentationSite.dual_comparison_inverse_rev A)
  right_inv x := congrArg (fun k : Hom (DualNumber (Carrier A)) (DualNumber (Carrier A)) => k x)
    (SmoothPresentationSite.dual_comparison_inverse A)

private def doubleDual (A : Code) :
    Carrier (δ (δ A)) ≃ DualNumber (DualNumber (Carrier A)) :=
  (singleDual (δ A)).trans {
    toFun := dual (dualToActual A)
    invFun := dual (dualFromActual A)
    left_inv x := TrivSqZeroExt.ext ((singleDual A).left_inv x.fst) ((singleDual A).left_inv x.snd)
    right_inv x := TrivSqZeroExt.ext ((singleDual A).right_inv x.fst) ((singleDual A).right_inv x.snd) }

private theorem both_map {A B : Code} (f : A ⟶ B) (x : Carrier (δ (δ A))) :
    doubleDual B (smoothMap (dualMap (dualMap f)) x) =
      dual (dual (smoothMap f)) (doubleDual A x) := by
  change dual (dualToActual B) (dualToActual (δ B) _) = _
  rw [dualMap_actual]
  exact TrivSqZeroExt.ext (dualMap_actual f _) (dualMap_actual f _)

abbrev twice (n : ℕ) := dualSheaf (dualSheaf (scalarPower n))

/-- Read both dual presentations, including the product coefficient. -/
def coefficients (U : Siteᵒᵖ) :
    (twice n).obj.obj U ≃ (space n).obj.obj U :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) (doubleDual U.unop.unop)).trans packData.symm

theorem coefficients_natural {U V : Siteᵒᵖ} (f : U ⟶ V) (z : (twice n).obj.obj U) :
    coefficients V ((twice n).obj.map f z) = (space n).obj.map f (coefficients U z) := by
  apply (packData (A := Carrier V.unop.unop) (n := n)).injective
  funext i
  exact both_map f.unop.unop (z i)

abbrev lifted := SmoothQuotientProbe.prolong (SmoothQuotientProbe.prolong a.original.action)

private theorem dual_act {A B : Type} [CommRing A] [Algebra ℝ A] [Structure A]
    [CommRing B] [Algebra ℝ B] [Structure B] (k : Hom B (DualNumber A))
    (f : Operation n) (z : Fin n → DualNumber B) :
    dual k (act f z) =
      @act (DualNumber (DualNumber A)) inferInstance inferInstance inferInstance n f
        (fun i => dual k (z i)) := (dual k).map_act _ _

private theorem fixed (U : Siteᵒᵖ) (g : G) (z : (twice n).obj.obj U) :
    coefficients U (a.lifted.act U ((constantLabel G).app U g) z) =
      a.representation.act U ((constantLabel G).app U g) (coefficients U z) := by
  let A := U.unop.unop
  have shift (B : Code) :
      (locallyConstantGroup G).obj.map (stageMap (inl B)) ((constantLabel G).app (atStage B) g) =
        (constantLabel G).app (atStage (δ B)) g :=
    (ConcreteCategory.congr_hom ((constantLabel G).naturality (stageMap (inl B))) g).symm
  change coefficients U (a.original.act (atStage (δ (δ A))) _ z) = _
  rw [shift A,shift (δ A),Representation.act_constant,Representation.act_constant]
  apply (packData (A := Carrier A) (n := n)).injective
  funext i
  have h := (dualToActual (δ A)).map_act (a.coord g i) z
  exact (congrArg (dual (dualToActual A)) h).trans (dual_act (dualToActual A) (a.coord g i) _)

/-- On disconnected stages labels need only be locally constant. -/
theorem coefficients_act (U : Siteᵒᵖ) (g : (locallyConstantGroup G).obj.obj U)
    (z : (twice n).obj.obj U) :
    coefficients U (a.lifted.act U g z) =
      a.representation.act U g (coefficients U z) := by
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp (space n).property) _
    (Presheaf.imageSieve_mem SmoothOpenSite.topology (constantLabel G) g)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨k,hk⟩ := hf
  rw [← coefficients_natural, a.lifted.natural, a.representation.act_natural,
    ← coefficients_natural, ← hk]
  exact a.fixed _ k _

variable {X Y : Sheaf SmoothOpenSite.topology Type}

private def encode (P : Object a.representation.action X) : Object a.lifted X where
  torsor := P.torsor
  value x p := (coefficients x.obj).symm (P.value x p)
  natural {x y} f p := by
    apply (coefficients y.obj).injective
    rw [coefficients_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, P.natural]
  equivariant x g p := by
    apply (coefficients x.obj).injective
    rw [coefficients_act, Equiv.apply_symm_apply, Equiv.apply_symm_apply, P.equivariant]
    rfl

private def decode (Q : Object a.lifted X) : Object a.representation.action X where
  torsor := Q.torsor
  value x p := coefficients x.obj (Q.value x p)
  natural f p := (coefficients_natural f.hom _).symm.trans
    (congrArg (coefficients _) (Q.natural f p))
  equivariant x g p := (congrArg (coefficients _) (Q.equivariant x g p)).trans
    (a.coefficients_act _ _ _)


variable (X)

private def encodeFunctor : Object a.representation.action X ⥤ Object a.lifted X where
  obj := a.encode
  map f := {
    torsorArrow := f.torsorArrow
    preserves x p := congrArg (coefficients x.obj).symm (f.preserves x p) }

private def decodeFunctor : Object a.lifted X ⥤ Object a.representation.action X where
  obj := a.decode
  map f := {
    torsorArrow := f.torsorArrow
    preserves x p := congrArg (coefficients x.obj) (f.preserves x p) }

private def coordinateEquivalence : Object a.representation.action X ≌ Object a.lifted X :=
  CategoryTheory.Equivalence.mk (a.encodeFunctor X) (a.decodeFunctor X)
    (NatIso.ofComponents (fun P => SheafActionQuotient.Arrow.toIso {
      torsorArrow := SheafTorsor.Arrow.ident P.torsor
      preserves x p := (coefficients x.obj).apply_symm_apply (P.value x p) })
      (fun {_ _} f => by
        apply SheafActionQuotient.Arrow.ext
        apply SheafTorsor.Arrow.ext
        ext x p
        rfl))
    (NatIso.ofComponents (fun P => SheafActionQuotient.Arrow.toIso {
      torsorArrow := SheafTorsor.Arrow.ident P.torsor
      preserves x p := ((coefficients x.obj).symm_apply_apply (P.value x p)).symm })
      (fun {_ _} f => by
        apply SheafActionQuotient.Arrow.ext
        apply SheafTorsor.Arrow.ext
        ext x p
        rfl))

/-- The four coefficient quotient, evaluated at any sheaf parameter, gives
the entire groupoid of quotient families on the independent double probe. -/
def quotientEquivalence :
    Object a.representation.action X ≌ Object a.original.action
      (SheafRelation.product D (SheafRelation.product D X)) :=
  (a.coordinateEquivalence X).trans
    ((SmoothQuotientProbe.equivalence (SmoothQuotientProbe.prolong a.original.action) X).trans
      (SmoothQuotientProbe.equivalence a.original.action _))

theorem quotient_baseChange {X : Sheaf SmoothOpenSite.topology Type} (f : Y ⟶ X) :
    restriction f ⋙ (a.quotientEquivalence Y).functor =
      (a.quotientEquivalence X).functor ⋙ restriction
        (SheafFunction.parameterMap D (SheafFunction.parameterMap D f)) := rfl


open SheafRelation (product snd)
abbrev thick := product D (product D X)
abbrev project : thick X ⟶ X := snd _ _ ≫ snd _ _

/-- The quotient functor pulls back the underlying torsor and all its arrows. -/
theorem quotient_forget :
    (a.quotientEquivalence X).functor ⋙ SheafActionQuotient.forget =
      SheafActionQuotient.forget ⋙ SheafTorsor.restriction (project X) := rfl

variable {X} {A : SplitSheaf.Ty X}
open SheafActionQuotient.Descent

private def rearrange (A : SplitSheaf.Ty X) :
    SplitSheaf.extension (SplitSheaf.tySub A (project X)) ⟶ thick (SplitSheaf.extension A) :=
  ⟨{app _ := ↾fun z => (z.1.1,z.1.2.1,⟨z.1.2.2,z.2⟩)
    naturality _ _ _ := rfl}⟩

private def atPair (x : (thick X).obj.Elements) (z : (space n).obj.obj x.obj) :=
  (scalarPower n).obj.map (stageMap (nilpotentEvaluation x.val.1))
    ((dualSheaf (scalarPower n)).obj.map (stageMap (nilpotentEvaluation x.val.2.1))
      ((coefficients x.obj).symm z))

/-- Evaluate the local family directly. The original overlap transport
acts on the same torsor fibers over both infinitesimal coordinates. -/
def evaluateDatum (d : Datum (a := a.representation.action) A) :
    Datum (a := a.original.action) (SplitSheaf.tySub A (project X)) where
  localObject := reindex ((a.quotientEquivalence _).functor.obj d.localObject) (rearrange A)
  torsorDatum := (d.baseChange (project X)).torsorDatum
  value_compatible x b c t :=
    congrArg (atPair (n := n) x)
      (d.value_compatible ((project X).hom.mapElements.obj x) b c t)

private def evaluateMap {d e : Datum (a := a.representation.action) A} (h : Map d e) :
    Map (a.evaluateDatum d) (a.evaluateDatum e) where
  torsorMap := (h.baseChange (project X)).torsorMap
  preserves x p := congrArg (atPair (n := n)
    ((SplitSheaf.p (SplitSheaf.tySub A (project X))).hom.mapElements.obj x))
    (h.preserves ((SplitSheaf.lift A (project X)).hom.mapElements.obj x) p)


def onCocycles (A : SplitSheaf.Ty X) :
    Datum (a := a.representation.action) A ⥤
      Datum (a := a.original.action) (SplitSheaf.tySub A (project X)) where
  obj := a.evaluateDatum
  map := a.evaluateMap
  map_id _ := Map.ext_hom _ _ rfl
  map_comp _ _ := Map.ext_hom _ _ rfl

variable [Presheaf.IsLocallySurjective SmoothOpenSite.topology (SplitSheaf.p A).hom]
local instance projectCover : Presheaf.IsLocallySurjective SmoothOpenSite.topology
    (SplitSheaf.p (SplitSheaf.tySub A (project X))).hom :=
  SheafCover.baseChangeCover_isLocallySurjective (A := A) (project X)


private def recovery (d : Datum (a := a.representation.action) A) :
    Map (canonicalDatum (SplitSheaf.tySub A (project X))
      ((a.quotientEquivalence X).functor.obj d.object)) (a.evaluateDatum d) where
  torsorMap := (d.baseChangeRecoveryMap (project X)).torsorMap
  preserves x p := congrArg (atPair (n := n)
    ((SplitSheaf.p (SplitSheaf.tySub A (project X))).hom.mapElements.obj x))
    ((d.baseChangeRecoveryMap (project X)).preserves x p)

private def glue (d : Datum (a := a.representation.action) A) :
    SheafActionQuotient.Arrow ((a.quotientEquivalence X).functor.obj d.object)
      (a.evaluateDatum d).object :=
  (canonicalEmbedding _ _).comp (a.recovery d).arrow

/-- Gluing after evaluating the actual cocycle agrees naturally with
evaluating the glued family. -/
def gluing :
    descentFunctor a.representation.action A ⋙ (a.quotientEquivalence X).functor ≅
      a.onCocycles A ⋙ descentFunctor a.original.action (SplitSheaf.tySub A (project X)) :=
  NatIso.ofComponents (fun d => (a.glue d).toIso) (by
    intro d e h
    apply SheafActionQuotient.Arrow.ext
    have he := congrArg SheafActionQuotient.Arrow.torsorArrow
      (Map.baseChangeComparison_naturality h (project X))
    exact he)

end Orbifolds.MixedTransport.Action
