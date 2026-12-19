import SquareKit.Internal.Cubical.SmoothSectionCurry

/-! Curry a family of arguments over three successive pullbacks and compare restriction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits
universe u
variable {W A B U M P D E : Ordinary.{u}}
    {f : A ⟶ W} {g : B ⟶ A} (i : B ⟶ U) (q : M ⟶ U)
    {s : D ⟶ P} {t : D ⟶ A} {σ : P ⟶ W}
    {r : E ⟶ D} {v : E ⟶ B}
    (h : IsPullback s t σ f) (k : IsPullback r v t g)

abbrev AboveMap {W A P : Ordinary.{u}} (f : A ⟶ W) (σ : P ⟶ W) :=
  {z : P ⟶ A // z ≫ f = σ}

def readOver (k : IsPullback r v t g) :
    AboveMap (display g i q) t ≃ AboveMap q (v ≫ i) :=
  Equiv.ofBijective (fun z => ⟨atSquare k z.val z.property, atSquare_over k _ _⟩)
    ⟨fun a b e => Subtype.ext (atSquare_ext k a.property b.property (congrArg Subtype.val e)),
     fun z => by
       obtain ⟨a, b, c⟩ := atSquare_exists k z.val z.property
       exact ⟨⟨a, b⟩, Subtype.ext c⟩⟩

def readOverId (h : IsPullback s t σ f) {C : Ordinary.{u}} (a : C ⟶ A) :
    AboveMap (productMap f a) σ ≃ AboveMap a t :=
  (readOver (𝟙 _) a h).trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro x
    simp))

def AboveMap.pre {P' : Ordinary.{u}} {σ' : P' ⟶ W} {C : Ordinary.{u}} {j : C ⟶ W} (z : AboveMap j σ)
    (a : P' ⟶ P) (w : a ≫ σ = σ') : AboveMap j σ' :=
  ⟨a ≫ z.val, by rw [Category.assoc, z.property, w]⟩

variable {V X : Ordinary.{u}} {j : W ⟶ V} {m : P ⟶ X} {τ : X ⟶ V}
    (p : IsPullback m σ τ j)

abbrev nested (j : W ⟶ V) (f : A ⟶ W) (g : B ⟶ A) :=
  productMap j (productMap f (display g i q))

def readNested (p : IsPullback m σ τ j) (h : IsPullback s t σ f) (k : IsPullback r v t g) :
    AboveMap (nested i q j f g) τ ≃ AboveMap q (v ≫ i) :=
  (readOverId p _).trans ((readOverId h _).trans (readOver i q k))

def nest (p : IsPullback m σ τ j) (h : IsPullback s t σ f) (k : IsPullback r v t g) :
    AboveMap (display ((g ≫ f) ≫ j) i q) τ ≃ AboveMap (nested i q j f g) τ :=
  (readOver i q ((k.paste_horiz h).paste_horiz p)).trans (readNested i q p h k).symm

include p h k in
theorem read_nest (z : AboveMap (display ((g ≫ f) ≫ j) i q) τ) :
    (readNested i q p h k (nest i q p h k z)).val =
      atSquare ((k.paste_horiz h).paste_horiz p) z.val z.property :=
  congrArg Subtype.val ((readNested i q p h k).apply_symm_apply _)

variable {P' D' E' X' : Ordinary.{u}} {s' : D' ⟶ P'} {t' : D' ⟶ A} {σ' : P' ⟶ W}
    {r' : E' ⟶ D'} {v' : E' ⟶ B} (h' : IsPullback s' t' σ' f) (k' : IsPullback r' v' t' g)
    {m' : P' ⟶ X'} {τ' : X' ⟶ V} (p' : IsPullback m' σ' τ' j)
    (x : X' ⟶ X) (a : P' ⟶ P) (b : D' ⟶ D) (c : E' ⟶ E)
    (u : x ≫ τ = τ') (y : a ≫ m = m' ≫ x) (w : a ≫ σ = σ')
    (l : b ≫ s = s' ≫ a) (o : b ≫ t = t') (d : c ≫ r = r' ≫ b) (e : c ≫ v = v')

include h h' w l o in
theorem readOverId_pre {C : Ordinary.{u}} {β : C ⟶ A} (z : AboveMap (productMap f β) σ) :
    readOverId h' β (z.pre a w) = (readOverId h β z).pre b o :=
  Subtype.ext (atSquare_pre h h' a b w l o z.val z.property)

include k k' o d e in
theorem readOver_pre (z : AboveMap (display g i q) t) :
    readOver i q k' (z.pre b o) =
      (readOver i q k z).pre c (show c ≫ v ≫ i = v' ≫ i by rw [← Category.assoc, e]) := by
  apply Subtype.ext
  exact atSquare_pre k k' b c o d e z.val z.property

include p h k p' h' k' u y w l o d e in
theorem readNested_pre (z : AboveMap (nested i q j f g) τ) :
    readNested i q p' h' k' (z.pre x u) =
      (readNested i q p h k z).pre c (show c ≫ v ≫ i = v' ≫ i by rw [← Category.assoc, e]) := by
  simp only [readNested, Equiv.trans_apply, readOverId_pre p p' x a u y w,
    readOverId_pre h h' a b w l o, readOver_pre i q k k' b c o d e]

private theorem commute {A B C D E F : Type u}
    (p : A ≃ B) (q : C ≃ B) (r : D ≃ E) (s : F ≃ E)
    (a : A → D) (b : B → E) (c : C → F)
    (l : ∀ z, r (a z) = b (p z)) (m : ∀ z, s (c z) = b (q z)) (z : A) :
    (r.trans s.symm) (a z) = c ((p.trans q.symm) z) := by
  apply s.injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, m, l]

include p h k p' h' k' u y w l o d e in
theorem nest_pre (z : AboveMap (display ((g ≫ f) ≫ j) i q) τ) :
    nest i q p' h' k' (z.pre x u) = (nest i q p h k z).pre x u := by
  have F : c ≫ (r ≫ s) ≫ m = ((r' ≫ s') ≫ m') ≫ x := by
    rw [Category.assoc r, ← Category.assoc c, d, Category.assoc, ← Category.assoc b, l,
      Category.assoc, y]
    simp only [Category.assoc]
  exact commute (readOver i q ((k.paste_horiz h).paste_horiz p)) (readNested i q p h k)
    (readOver i q ((k'.paste_horiz h').paste_horiz p')) (readNested i q p' h' k')
    (fun z => z.pre x u) (fun z => z.pre c (by rw [← Category.assoc, e])) (fun z => z.pre x u)
    (readOver_pre i q _ _ x c u F e) (readNested_pre i q h k p h' k' p' x a b c u y w l o d e) z

end SquareKit.Cubical.SmoothModes.SectionSpace
