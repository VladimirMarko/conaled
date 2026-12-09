import SquareKit.SheafBaseChange

/-! Closed predicates, local logical operations and actual subtype sheaves.
Falsehood includes empty-covered stages. No predicate is assumed decidable. -/
namespace SquareKit.SheafPredicate
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B : Sheaf J (Type w)}

abbrev Closed (P : Subfunctor A.obj) := Presieve.IsSheaf J P.toFunctor

def bottom (A : Sheaf J (Type w)) : Subfunctor A.obj :=
  (⊥ : Subfunctor A.obj).sheafify J

theorem bottom_closed : Closed (bottom A) :=
  Subfunctor.sheafify_isSheaf _ ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)

theorem mem_bottom {U : Cᵒᵖ} (a : A.obj.obj U) :
    (bottom A).obj U a ↔ (⊥ : Sieve U.unop) ∈ J U.unop := by
  change (⊥ : Subfunctor A.obj).sieveOfSection a ∈ J U.unop ↔ _
  rfl

theorem bottom_le (P : Subfunctor A.obj) (hP : Closed P) : bottom A ≤ P :=
  Subfunctor.sheafify_le _ _ bot_le
    ((isSheaf_iff_isSheaf_of_type _ _).mp A.property) hP

def join (P Q : Subfunctor A.obj) : Subfunctor A.obj := (P ⊔ Q).sheafify J

theorem join_closed (P Q : Subfunctor A.obj) : Closed (join P Q) :=
  Subfunctor.sheafify_isSheaf _ ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)

theorem join_le (P Q R : Subfunctor A.obj) (hR : Closed R) :
    join P Q ≤ R ↔ P ≤ R ∧ Q ≤ R := by
  constructor
  · intro h
    exact sup_le_iff.mp (((P ⊔ Q).le_sheafify J).trans h)
  · intro h
    exact Subfunctor.sheafify_le _ _ (sup_le h.1 h.2)
      ((isSheaf_iff_isSheaf_of_type _ _).mp A.property) hR

/-- Implication tests all further restrictions, including empty stages. -/
def implication (P Q : Subfunctor A.obj) : Subfunctor A.obj where
  obj U := {a | ∀ {V : Cᵒᵖ} (f : U ⟶ V), P.obj V (A.obj.map f a) →
    Q.obj V (A.obj.map f a)}
  map := by
    intro U V f a ha W g hp
    simpa only [Functor.map_comp, types_comp_apply] using
      ha (f ≫ g) (by simpa only [Functor.map_comp, types_comp_apply] using hp)

theorem implication_adjunction (P Q R : Subfunctor A.obj) :
    R ≤ implication P Q ↔ R ⊓ P ≤ Q := by
  constructor
  · intro h U a ha
    have hid : A.obj.map (𝟙 U) a = a := by rw [A.obj.map_id]; rfl
    have hp : P.obj U (A.obj.map (𝟙 U) a) := hid.symm ▸ ha.2
    have hq := h U ha.1 (𝟙 U) hp
    rwa [hid] at hq
  · intro h U a ha V f hp
    exact h V ⟨R.map f ha, hp⟩

theorem implication_elim (P Q : Subfunctor A.obj) : implication P Q ⊓ P ≤ Q :=
  (implication_adjunction P Q _).mp le_rfl

theorem implication_closed (P Q : Subfunctor A.obj) (hQ : Closed Q) :
    Closed (implication P Q) := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).mp A.property
  apply (Subfunctor.isSheaf_iff _ hA).mpr
  intro U a ha V f hp
  apply (Subfunctor.isSheaf_iff Q hA).mp hQ V (A.obj.map f a)
  apply J.superset_covering _ (J.pullback_stable f.unop ha)
  intro W g hg
  have hp' := P.map g.op hp
  have he : A.obj.map (g ≫ f.unop).op a = A.obj.map g.op (A.obj.map f a) := by
    simp
  change (implication P Q).obj (op W) (A.obj.map (g ≫ f.unop).op a) at hg
  rw [he] at hg
  exact implication_elim P Q (op W) ⟨hg, hp'⟩

theorem sheafify_preimage (P : Subfunctor B.obj) (f : A ⟶ B) :
    (P.sheafify J).preimage f.hom = (P.preimage f.hom).sheafify J := by
  ext U a
  change P.sieveOfSection (f.hom.app U a) ∈ J U.unop ↔
    (P.preimage f.hom).sieveOfSection a ∈ J U.unop
  have h : P.sieveOfSection (f.hom.app U a) = (P.preimage f.hom).sieveOfSection a := by
    ext V g
    change P.obj (op V) (B.obj.map g.op (f.hom.app U a)) ↔
      P.obj (op V) (f.hom.app (op V) (A.obj.map g.op a))
    rw [NatTrans.naturality_apply]
  rw [h]

theorem bottom_preimage (f : A ⟶ B) : (bottom B).preimage f.hom = bottom A :=
  sheafify_preimage ⊥ f

theorem join_preimage (P Q : Subfunctor B.obj) (f : A ⟶ B) :
    (join P Q).preimage f.hom = join (P.preimage f.hom) (Q.preimage f.hom) :=
  sheafify_preimage (P ⊔ Q) f

theorem implication_preimage (P Q : Subfunctor B.obj) (f : A ⟶ B) :
    (implication P Q).preimage f.hom = implication (P.preimage f.hom) (Q.preimage f.hom) := by
  ext U a
  constructor <;> intro h V g hp
  · change Q.obj V (f.hom.app V (A.obj.map g a))
    rw [NatTrans.naturality_apply]
    apply h g
    change P.obj V (f.hom.app V (A.obj.map g a)) at hp
    rwa [NatTrans.naturality_apply] at hp
  · rw [← NatTrans.naturality_apply]
    apply h g
    change P.obj V (f.hom.app V (A.obj.map g a))
    rwa [NatTrans.naturality_apply]

def subtype (P : Subfunctor A.obj) (hP : Closed P) : Sheaf J (Type w) :=
  ⟨P.toFunctor, (isSheaf_iff_isSheaf_of_type _ _).mpr hP⟩

def inclusion (P : Subfunctor A.obj) (hP : Closed P) : subtype P hP ⟶ A := ⟨P.ι⟩

def lift (P : Subfunctor A.obj) (hP : Closed P) (f : B ⟶ A)
    (hf : ∀ U b, P.obj U (f.hom.app U b)) : B ⟶ subtype P hP := ⟨{
  app U := ↾fun b => ⟨f.hom.app U b, hf U b⟩
  naturality U V g := by
    ext b
    apply Subtype.ext
    exact NatTrans.naturality_apply f.hom g b }⟩

@[simp] theorem lift_inclusion (P : Subfunctor A.obj) (hP : Closed P) (f : B ⟶ A)
    (hf : ∀ U b, P.obj U (f.hom.app U b)) : lift P hP f hf ≫ inclusion P hP = f := rfl

instance inclusion_mono (P : Subfunctor A.obj) (hP : Closed P) : Mono (inclusion P hP) where
  right_cancellation f g h := by
    ext U b
    apply Subtype.ext
    exact congrArg (fun k => k.hom.app U b) h

/-- Substitution restricts a subtype through its actual defining predicate. -/
def reindexMap (P : Subfunctor B.obj) (hP : Closed P) (f : A ⟶ B) :
    subtype (P.preimage f.hom) (SheafImage.preimage_isSheaf P f hP) ⟶ subtype P hP :=
  lift P hP (inclusion _ _ ≫ f) (fun _ a => a.property)

theorem subtype_pullback (P : Subfunctor B.obj) (hP : Closed P) (f : A ⟶ B) :
    IsPullback (reindexMap P hP f) (inclusion _ _) (inclusion P hP) f := by
  open Limits in
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rfl)
    (fun s => lift _ _ s.snd (fun U a => ?_)) ?_ ?_ ?_)
  · have h := congrArg (fun k => k.hom.app U a) s.condition
    change (s.fst.hom.app U a).val = f.hom.app U (s.snd.hom.app U a) at h
    change P.obj U (f.hom.app U (s.snd.hom.app U a))
    rw [← h]
    exact (s.fst.hom.app U a).property
  · intro s
    apply (cancel_mono (inclusion P hP)).mp
    exact s.condition.symm
  · intro s
    rfl
  · intro s l _ hr
    apply (cancel_mono (inclusion _ _)).mp
    exact hr

/-- Truncating the inhabitants of a proposition recovers that proposition. -/
theorem subtype_image (P : Subfunctor A.obj) (hP : Closed P) :
    SheafImage.localImage ⊤ (inclusion P hP) = P := by
  have h : (⊤ : Subfunctor (subtype P hP).obj).image (inclusion P hP).hom = P := by
    ext U a
    constructor
    · rintro ⟨b, _, rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a, ha⟩, trivial, rfl⟩
  change ((⊤ : Subfunctor (subtype P hP).obj).image _).sheafify J = P
  rw [h]
  exact (P.eq_sheafify ((isSheaf_iff_isSheaf_of_type _ _).mp A.property) hP).symm

end SquareKit.SheafPredicate
