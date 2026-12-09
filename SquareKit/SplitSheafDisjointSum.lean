import SquareKit.SplitSheafIsProposition
import SquareKit.SplitSheafLogic
import SquareKit.SheafCoproductGeometry

/-! Disjoint proposition displays: their actual sheaf coproduct agrees with local
logical disjunction. Empty-covered stages use separation, not host falsehood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SplitSheaf
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}
def sumDiagram (A B : Ty Γ) : ULift.{max u v} Bool → Sheaf J (Type (max u v))
  | ⟨false⟩ => extension A
  | ⟨true⟩ => extension B
def sumDisplayLegs (A B : Ty Γ) : ∀ i, sumDiagram A B i ⟶ Γ
  | ⟨false⟩ => p A
  | ⟨true⟩ => p B
abbrev sumObject (A B : Ty Γ) := SheafCoproductLocal.total (sumDiagram A B)
def sumProjection (A B : Ty Γ) : sumObject A B ⟶ Γ :=
  SheafCoproductLocal.desc (sumDiagram A B) (sumDisplayLegs A B)

theorem section_eq_of_bottom {U : Cᵒᵖ} (γ : Γ.obj.obj U)
    (h : (SheafPredicate.bottom Γ).obj U γ)
    (D : Sheaf J (Type (max u v))) (x y : D.obj.obj U) : x = y := by
  have hc := (SheafPredicate.mem_bottom γ).mp h
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp D.property) ⊥ hc).isSeparatedFor.ext
  intro W f hf
  exact hf.elim

theorem sumProjection_injective (A B : Ty Γ) (hA : IsProposition A) (hB : IsProposition B)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val) :
    ∀ U, Function.Injective ((sumProjection A B).hom.app U) := by
  have hid : SheafCoproductLocal.desc (sumDiagram A B) (SheafCoproductLocal.inclusion (sumDiagram A B)) = 𝟙 _ := by
    apply colimit.hom_ext
    intro i
    change SheafCoproductLocal.inclusion (sumDiagram A B) i.as ≫
      SheafCoproductLocal.desc (sumDiagram A B) (SheafCoproductLocal.inclusion (sumDiagram A B)) =
      SheafCoproductLocal.inclusion (sumDiagram A B) i.as ≫ 𝟙 _
    rw [SheafCoproductLocal.inclusion_desc,Category.comp_id]
  have hc : ∀ (V : C) (i j : ULift.{max u v} Bool)
      (a : (sumDiagram A B i).obj.obj (op V)) (b : (sumDiagram A B j).obj.obj (op V)),
      (sumDisplayLegs A B i).hom.app (op V) a = (sumDisplayLegs A B j).hom.app (op V) b →
      (SheafCoproductLocal.inclusion (sumDiagram A B) i).hom.app (op V) a =
        (SheafCoproductLocal.inclusion (sumDiagram A B) j).hom.app (op V) b := by
    intro V i j a b e
    rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    cases i <;> cases j
    · have he := proposition_projection A hA (op V) e
      cases he
      rfl
    · rcases a with ⟨γ,a⟩
      rcases b with ⟨δ,b⟩
      change γ = δ at e
      subst δ
      exact section_eq_of_bottom γ (disjoint (Γ.obj.elementsMk (op V) γ) a b) (sumObject A B) _ _
    · rcases a with ⟨γ,a⟩
      rcases b with ⟨δ,b⟩
      change γ = δ at e
      subst δ
      exact section_eq_of_bottom γ (disjoint (Γ.obj.elementsMk (op V) γ) b a) (sumObject A B) _ _
    · have he := proposition_projection B hB (op V) e
      cases he
      rfl
  intro U x y h
  have hh := SheafCoproductLocal.desc_fiber_constant (sumDiagram A B) (sumDisplayLegs A B)
    (SheafCoproductLocal.inclusion (sumDiagram A B)) hc U.unop x y h
  simpa [hid] using hh

theorem sumProjection_mono (A B : Ty Γ) (hA : IsProposition A) (hB : IsProposition B)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val) : Mono (sumProjection A B) := by
  let : ∀ U, Mono ((sumProjection A B).hom.app U) := fun U =>
    (mono_iff_injective _).mpr (sumProjection_injective A B hA hB disjoint U)
  let : Mono (sumProjection A B).hom := NatTrans.mono_of_mono_app _
  apply (sheafToPresheaf J (Type (max u v))).mono_of_mono_map
  change Mono (sumProjection A B).hom
  infer_instance

def sumToLogical (A B : Ty Γ) : sumObject A B ⟶ extension (localOr A B) :=
  SheafCoproductLocal.desc (sumDiagram A B) (fun i => match i with
    | ⟨false⟩ => localOrLeft A B
    | ⟨true⟩ => localOrRight A B)

theorem sumToLogical_projection (A B : Ty Γ) : sumToLogical A B ≫ p (localOr A B) = sumProjection A B := by
  apply colimit.hom_ext
  rintro ⟨⟨i⟩⟩
  cases i <;> simp [sumToLogical,sumProjection,SheafCoproductLocal.desc,SheafCoproductLocal.diagram,
    sumDiagram,sumDisplayLegs,localOrLeft_projection,localOrRight_projection]

variable (A B : Ty Γ) (hA : IsProposition A) (hB : IsProposition B)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val)

include hA hB disjoint in
theorem localOr_le_sumRange :
    SheafPredicate.join (SheafTruncation.predicate (p A)) (SheafTruncation.predicate (p B)) ≤
      Subfunctor.range (sumProjection A B).hom := by
  apply (SheafPredicate.join_le _ _ _
    (SheafTruncation.range_closed _ (sumProjection_injective A B hA hB disjoint))).mpr
  constructor
  · apply (SheafImage.adjunction ⊤ (p A) _
      (SheafTruncation.range_closed _ (sumProjection_injective A B hA hB disjoint))).mpr
    intro U a _
    refine ⟨(SheafCoproductLocal.inclusion (sumDiagram A B) ⟨false⟩).hom.app U a,?_⟩
    exact congrArg (fun f => f.hom.app U a)
      (SheafCoproductLocal.inclusion_desc (sumDiagram A B) (sumDisplayLegs A B) ⟨false⟩)
  · apply (SheafImage.adjunction ⊤ (p B) _
      (SheafTruncation.range_closed _ (sumProjection_injective A B hA hB disjoint))).mpr
    intro U b _
    refine ⟨(SheafCoproductLocal.inclusion (sumDiagram A B) ⟨true⟩).hom.app U b,?_⟩
    exact congrArg (fun f => f.hom.app U b)
      (SheafCoproductLocal.inclusion_desc (sumDiagram A B) (sumDisplayLegs A B) ⟨true⟩)

def sumFromLogical : extension (localOr A B) ⟶ sumObject A B :=
  SheafPredicate.lift _ (SheafTruncation.range_closed _ (sumProjection_injective A B hA hB disjoint))
    (p (localOr A B)) (fun U x => localOr_le_sumRange A B hA hB disjoint U x.2.down.down) ≫
      (SheafTruncation.rangeIso _ (sumProjection_injective A B hA hB disjoint)).inv

theorem sumFromLogical_projection :
    sumFromLogical A B hA hB disjoint ≫ sumProjection A B = p (localOr A B) := by
  have hi := congrArg (fun k => (SheafTruncation.rangeIso _ (sumProjection_injective A B hA hB disjoint)).inv ≫ k)
    (SheafTruncation.rangeIso_projection _ (sumProjection_injective A B hA hB disjoint))
  simp only [←Category.assoc,Iso.inv_hom_id,Category.id_comp] at hi
  unfold sumFromLogical
  rw [Category.assoc,←hi]
  rfl

def sumLocalOrIso : sumObject A B ≅ extension (localOr A B) where
  hom := sumToLogical A B
  inv := sumFromLogical A B hA hB disjoint
  hom_inv_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply sumProjection_injective A B hA hB disjoint U
    exact congrArg (fun f => f.hom.app U x) (show
      (sumToLogical A B ≫ sumFromLogical A B hA hB disjoint) ≫ sumProjection A B = (𝟙 _) ≫ sumProjection A B by
        rw [Category.assoc,sumFromLogical_projection,sumToLogical_projection,Category.id_comp])
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply proposition_projection (localOr A B) (localOr_proposition A B) U
    exact congrArg (fun f => f.hom.app U x) (show
      (sumFromLogical A B hA hB disjoint ≫ sumToLogical A B) ≫ p (localOr A B) = (𝟙 _) ≫ p (localOr A B) by
        rw [Category.assoc,sumToLogical_projection,sumFromLogical_projection,Category.id_comp])


omit hA hB disjoint in
def sumMap {Δ : Sheaf J (Type (max u v))} (σ : Δ ⟶ Γ) :
    sumObject (tySub A σ) (tySub B σ) ⟶ sumObject A B :=
  SheafCoproductLocal.desc (sumDiagram (tySub A σ) (tySub B σ)) (fun i => match i with
    | ⟨false⟩ => lift A σ ≫ SheafCoproductLocal.inclusion (sumDiagram A B) ⟨false⟩
    | ⟨true⟩ => lift B σ ≫ SheafCoproductLocal.inclusion (sumDiagram A B) ⟨true⟩)

omit hA hB disjoint in
theorem sumMap_projection {Δ : Sheaf J (Type (max u v))} (σ : Δ ⟶ Γ) :
    sumMap A B σ ≫ sumProjection A B = sumProjection (tySub A σ) (tySub B σ) ≫ σ := by
  apply colimit.hom_ext
  rintro ⟨⟨i⟩⟩
  cases i <;> simp [sumMap,sumProjection,SheafCoproductLocal.desc,SheafCoproductLocal.diagram,
    SheafCoproductLocal.inclusion,sumDisplayLegs,sumDiagram,Category.assoc]

omit hA hB disjoint in
theorem sumToLogical_natural {Δ : Sheaf J (Type (max u v))} (σ : Δ ⟶ Γ) :
    sumMap A B σ ≫ sumToLogical A B = sumToLogical (tySub A σ) (tySub B σ) ≫ localOrMap A B σ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply proposition_projection (localOr A B) (localOr_proposition A B) U
  exact congrArg (fun f => f.hom.app U x) (show
    (sumMap A B σ ≫ sumToLogical A B) ≫ p (localOr A B) =
      (sumToLogical (tySub A σ) (tySub B σ) ≫ localOrMap A B σ) ≫ p (localOr A B) by
        rw [Category.assoc,sumToLogical_projection,sumMap_projection,Category.assoc,
          localOrMap_projection,←Category.assoc,sumToLogical_projection])

include hA hB disjoint in
theorem sumFromLogical_natural {Δ : Sheaf J (Type (max u v))} (σ : Δ ⟶ Γ)
    (hA' : IsProposition (tySub A σ)) (hB' : IsProposition (tySub B σ))
    (disjoint' : ∀ (c : Δ.obj.Elements), (tySub A σ).family.obj c → (tySub B σ).family.obj c →
      (SheafPredicate.bottom Δ).obj c.obj c.val) :
    sumFromLogical (tySub A σ) (tySub B σ) hA' hB' disjoint' ≫ sumMap A B σ =
      localOrMap A B σ ≫ sumFromLogical A B hA hB disjoint := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply sumProjection_injective A B hA hB disjoint U
  exact congrArg (fun f => f.hom.app U x) (show
    (sumFromLogical (tySub A σ) (tySub B σ) hA' hB' disjoint' ≫ sumMap A B σ) ≫ sumProjection A B =
      (localOrMap A B σ ≫ sumFromLogical A B hA hB disjoint) ≫ sumProjection A B by
        rw [Category.assoc,sumMap_projection,←Category.assoc,sumFromLogical_projection,
          Category.assoc,sumFromLogical_projection,localOrMap_projection])
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type (max u v))}
theorem sumMap_pullback (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    IsPullback (sumMap A B σ) (sumProjection (tySub A σ) (tySub B σ)) (sumProjection A B) σ := by
  let a : ∀ i, sumDiagram (tySub A σ) (tySub B σ) i ⟶ sumDiagram A B i :=
    fun i => match i with
      | ⟨false⟩ => lift A σ
      | ⟨true⟩ => lift B σ
  have h := SheafCoproductGeometry.isPullback_desc (sumDiagram A B) (sumDisplayLegs A B) σ
    a (sumDisplayLegs (tySub A σ) (tySub B σ)) (by
      rintro ⟨i⟩
      cases i
      · exact extension_pullback A σ
      · exact extension_pullback B σ)
  convert h using 1 <;> try rfl
  apply colimit.hom_ext
  rintro ⟨⟨i⟩⟩
  cases i <;> simp [sumMap, SheafCoproductGeometry.map, SheafCoproductLocal.desc,
    SheafCoproductLocal.diagram, SheafCoproductLocal.inclusion, a]

theorem sumToLogical_left (A B : Ty Γ) :
    SheafCoproductLocal.inclusion (sumDiagram A B) ⟨false⟩ ≫ sumToLogical A B = localOrLeft A B :=
  SheafCoproductLocal.inclusion_desc _ _ _
theorem sumToLogical_right (A B : Ty Γ) :
    SheafCoproductLocal.inclusion (sumDiagram A B) ⟨true⟩ ≫ sumToLogical A B = localOrRight A B :=
  SheafCoproductLocal.inclusion_desc _ _ _
variable (A B : Ty Γ) (hA : IsProposition A) (hB : IsProposition B)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val)
theorem sumFromLogical_left :
    localOrLeft A B ≫ sumFromLogical A B hA hB disjoint =
      SheafCoproductLocal.inclusion (sumDiagram A B) ⟨false⟩ := by
  rw [← sumToLogical_left, Category.assoc]
  change _ ≫ (sumLocalOrIso A B hA hB disjoint).hom ≫ (sumLocalOrIso A B hA hB disjoint).inv = _
  simp

theorem sumFromLogical_right :
    localOrRight A B ≫ sumFromLogical A B hA hB disjoint =
      SheafCoproductLocal.inclusion (sumDiagram A B) ⟨true⟩ := by
  rw [← sumToLogical_right, Category.assoc]
  change _ ≫ (sumLocalOrIso A B hA hB disjoint).hom ≫ (sumLocalOrIso A B hA hB disjoint).inv = _
  simp
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type (max u v))}
theorem disjoint_sub (A B : Ty Γ)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val) (σ : Δ ⟶ Γ)
    (c : Δ.obj.Elements) (a : (tySub A σ).family.obj c) (b : (tySub B σ).family.obj c) :
    (SheafPredicate.bottom Δ).obj c.obj c.val :=
  (SheafPredicate.mem_bottom c.val).mpr
    ((SheafPredicate.mem_bottom (σ.hom.app c.obj c.val)).mp (disjoint (σ.hom.mapElements.obj c) a b))

theorem sumFromLogical_substitution (A B : Ty Γ) (hA : IsProposition A) (hB : IsProposition B)
    (disjoint : ∀ (c : Γ.obj.Elements), A.family.obj c → B.family.obj c →
      (SheafPredicate.bottom Γ).obj c.obj c.val) (σ : Δ ⟶ Γ) :
    sumFromLogical (tySub A σ) (tySub B σ) (proposition_sub A hA σ) (proposition_sub B hB σ)
      (disjoint_sub A B disjoint σ) ≫ sumMap A B σ =
        localOrMap A B σ ≫ sumFromLogical A B hA hB disjoint :=
  sumFromLogical_natural A B hA hB disjoint σ _ _ _
end SquareKit.SplitSheaf
