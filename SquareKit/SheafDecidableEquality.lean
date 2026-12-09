import SquareKit.SheafPredicate
import SquareKit.SheafRelation
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! Internal decidable equality uses a local disjunction, rather than a
decision of equality between whole sections. -/
namespace SquareKit.SheafDecidableEquality
open CategoryTheory Opposite SheafPredicate
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B : Sheaf J (Type w)}

def equality (A : Sheaf J (Type w)) : Subfunctor (SheafRelation.product A A).obj where
  obj _ := {p | p.1 = p.2}
  map f _ h := congrArg (A.obj.map f) h

theorem equality_closed (A : Sheaf J (Type w)) : Closed (equality A) := by
  apply (Subfunctor.isSheaf_iff _ (SheafRelation.product_isSheaf A A)).mpr
  intro U p hp
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp A.property) _ hp).isSeparatedFor.ext
  intro V f hf
  exact hf

def inequality (A : Sheaf J (Type w)) : Subfunctor (SheafRelation.product A A).obj :=
  implication (equality A) (bottom _)

theorem inequality_closed (A : Sheaf J (Type w)) : Closed (inequality A) :=
  implication_closed _ _ bottom_closed

theorem equality_inf_inequality (A : Sheaf J (Type w)) :
    equality A ⊓ inequality A = bottom _ := by
  apply le_antisymm
  · rw [inf_comm]
    exact implication_elim _ _
  · exact le_inf (bottom_le _ (equality_closed A)) (bottom_le _ (inequality_closed A))

def DecidableEquality (A : Sheaf J (Type w)) : Prop :=
  join (equality A) (inequality A) = ⊤

theorem unequal_means_empty {U : Cᵒᵖ} (x y : A.obj.obj U) :
    (inequality A).obj U (x, y) ↔
      ∀ {V : Cᵒᵖ} (f : U ⟶ V), A.obj.map f x = A.obj.map f y →
        (⊥ : Sieve V.unop) ∈ J V.unop := Iff.rfl

def pairMap (f : A ⟶ B) : SheafRelation.product A A ⟶ SheafRelation.product B B :=
  SheafRelation.lift (SheafRelation.fst _ _ ≫ f) (SheafRelation.snd _ _ ≫ f)

theorem equality_preimage (f : A ⟶ B) (hf : ∀ U, Function.Injective (f.hom.app U)) :
    (equality B).preimage (pairMap f).hom = equality A := by
  ext U p
  exact (hf U).eq_iff

/-- Equality decisions pull back along embeddings; membership is unrestricted. -/
theorem of_embedding (f : A ⟶ B) (hf : ∀ U, Function.Injective (f.hom.app U))
    (hB : DecidableEquality B) : DecidableEquality A := by
  have he := equality_preimage f hf
  have hn : (inequality B).preimage (pairMap f).hom = inequality A := by
    rw [inequality, implication_preimage, bottom_preimage, he]
    rfl
  have h := congrArg (fun P => P.preimage (pairMap f).hom) hB
  rw [join_preimage, he, hn] at h
  exact h

theorem subtype_decidable (P : Subfunctor A.obj) (hP : Closed P)
    (hA : DecidableEquality A) : DecidableEquality (subtype P hP) :=
  of_embedding (inclusion P hP) (fun _ => Subtype.val_injective) hA

def equalizer (f g : A ⟶ B) : Subfunctor A.obj :=
  (equality B).preimage (SheafRelation.lift f g).hom

def different (f g : A ⟶ B) : Subfunctor A.obj :=
  (inequality B).preimage (SheafRelation.lift f g).hom

theorem equalizer_or_different (f g : A ⟶ B) (hB : DecidableEquality B) :
    join (equalizer f g) (different f g) = ⊤ := by
  rw [equalizer, different, ← join_preimage, hB]
  rfl

/-- Equality is decided only for inhabitants of the same dependent fiber.
No decision of equality on the parameter sheaf is required. -/
def DecidableOver {Γ : Sheaf J (Type w)} (p : A ⟶ Γ) : Prop :=
  ∀ (U : Cᵒᵖ) (x y : A.obj.obj U), p.hom.app U x = p.hom.app U y →
    (join (equality A) (inequality A)).obj U (x, y)

theorem identity_over (A : Sheaf J (Type w)) : DecidableOver (𝟙 A) := by
  intro U x y h
  apply (equality A ⊔ inequality A).le_sheafify J U
  exact Or.inl h

theorem over_of_decidable {Γ : Sheaf J (Type w)} (p : A ⟶ Γ)
    (hA : DecidableEquality A) : DecidableOver p := by
  intro U x y _
  rw [hA]
  trivial

theorem decision_of_jointly_injective {Γ : Sheaf J (Type w)} (p : A ⟶ Γ) (labels : A ⟶ B)
    (hinj : ∀ U x y, p.hom.app U x = p.hom.app U y →
      labels.hom.app U x = labels.hom.app U y → x = y)
    {U : Cᵒᵖ} {x y : A.obj.obj U} (hxy : p.hom.app U x = p.hom.app U y)
    (hc : (join (equality B) (inequality B)).obj U
      (labels.hom.app U x, labels.hom.app U y)) :
    (join (equality A) (inequality A)).obj U (x, y) := by
  apply J.superset_covering _ hc
  intro V f hf
  have hp : p.hom.app (op V) (A.obj.map f.op x) =
      p.hom.app (op V) (A.obj.map f.op y) := by
    simp only [NatTrans.naturality_apply, hxy]
  rcases hf with he | hn
  · left
    apply hinj _ _ _ hp
    change B.obj.map f.op (labels.hom.app U x) = B.obj.map f.op (labels.hom.app U y) at he
    simpa only [NatTrans.naturality_apply] using he
  · right
    change (inequality A).obj (op V) (A.obj.map f.op x, A.obj.map f.op y)
    change (inequality B).obj (op V)
      (B.obj.map f.op (labels.hom.app U x), B.obj.map f.op (labels.hom.app U y)) at hn
    rw [unequal_means_empty]
    intro W g he
    apply (unequal_means_empty _ _).mp hn g
    rw [← NatTrans.naturality_apply labels.hom f.op,
      ← NatTrans.naturality_apply labels.hom f.op,
      ← NatTrans.naturality_apply labels.hom g,
      ← NatTrans.naturality_apply labels.hom g, he]

theorem over_of_labels {Γ : Sheaf J (Type w)} (p : A ⟶ Γ) (labels : A ⟶ B)
    (hinj : ∀ U x y, p.hom.app U x = p.hom.app U y →
      labels.hom.app U x = labels.hom.app U y → x = y)
    (hB : DecidableEquality B) : DecidableOver p := by
  intro U x y hxy
  apply decision_of_jointly_injective p labels hinj hxy
  rw [hB]
  trivial

/-- Reindexing along an arbitrary parameter map preserves fiberwise decisions. -/
theorem over_pullback {Γ Δ : Sheaf J (Type w)} {p : A ⟶ Γ} {q : B ⟶ Δ}
    {f : B ⟶ A} {σ : Δ ⟶ Γ} (sq : IsPullback f q p σ)
    (hA : DecidableOver p) : DecidableOver q := by
  intro U x y hxy
  apply decision_of_jointly_injective q f
    (fun V a b hq hf => Limits.Types.ext_of_isPullback
      (SheafImage.sections_isPullback sq V) hf hq) hxy
  apply hA
  have hc (z : B.obj.obj U) := congrArg (fun k => k.hom.app U z) sq.w
  exact (hc x).trans ((congrArg (σ.hom.app U) hxy).trans (hc y).symm)

theorem constant_over (F Γ : Sheaf J (Type w)) (hF : DecidableEquality F) :
    DecidableOver (SheafRelation.snd F Γ) :=
  over_of_labels _ (SheafRelation.fst F Γ)
    (fun _ _ _ hp hf => Prod.ext hf hp) hF

theorem subtype_over {Γ : Sheaf J (Type w)} (p : A ⟶ Γ)
    (P : Subfunctor A.obj) (hP : Closed P) (hA : DecidableOver p) :
    DecidableOver (inclusion P hP ≫ p) := by
  intro U x y hxy
  have hc := hA U x.val y.val hxy
  have he := equality_preimage (inclusion P hP) (fun _ => Subtype.val_injective)
  have hn : (inequality A).preimage (pairMap (inclusion P hP)).hom =
      inequality (subtype P hP) := by
    rw [inequality, implication_preimage, bottom_preimage, he]
    rfl
  have hp := join_preimage (equality A) (inequality A) (pairMap (inclusion P hP))
  rw [he, hn] at hp
  rw [← hp]
  exact hc

/-- Every proposition has decidable equality between its inhabitants. Its
membership and inhabitance remain unrestricted. -/
theorem proposition_over (P : Subfunctor A.obj) (hP : Closed P) :
    DecidableOver (inclusion P hP) :=
  subtype_over (𝟙 A) P hP (identity_over A)

/-- Locally bijective constant labels give a locally exhaustive equality
decision. Distinct labels can coincide only over an empty-covered stage. -/
theorem of_constant_labels {K : Type w} [DecidableEq K]
    (labels : (Functor.const Cᵒᵖ).obj K ⟶ A.obj)
    [Presheaf.IsLocallySurjective J labels] [Presheaf.IsLocallyInjective J labels] :
    DecidableEquality A := by
  apply top_unique
  intro U p _
  change (equality A ⊔ inequality A).sieveOfSection p ∈ J U.unop
  apply J.superset_covering _ (J.intersection_covering
    (Presheaf.imageSieve_mem J labels p.1) (Presheaf.imageSieve_mem J labels p.2))
  intro V f hf
  obtain ⟨x, hx⟩ := hf.1
  obtain ⟨y, hy⟩ := hf.2
  by_cases hxy : x = y
  · left
    change A.obj.map f.op p.1 = A.obj.map f.op p.2
    rw [← hx, ← hy, hxy]
  · right
    change (inequality A).obj (op V) (A.obj.map f.op p.1, A.obj.map f.op p.2)
    rw [← hx, ← hy, unequal_means_empty]
    intro W g he
    have hxg : A.obj.map g (labels.app (op V) x) = labels.app W x :=
      (NatTrans.naturality_apply labels g x).symm
    have hyg : A.obj.map g (labels.app (op V) y) = labels.app W y :=
      (NatTrans.naturality_apply labels g y).symm
    rw [hxg, hyg] at he
    have hc := Presheaf.equalizerSieve_mem J labels (X := W) x y he
    have hs : Presheaf.equalizerSieve (F := (Functor.const Cᵒᵖ).obj K)
        (X := W) x y = ⊥ := by
      ext T k
      exact iff_false_intro hxy
    rwa [hs] at hc

end SquareKit.SheafDecidableEquality
