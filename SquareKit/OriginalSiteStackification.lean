import SquareKit.StackDescentLifting
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Descent presentations on the original site

Covering sieves retain arbitrary joint covers and empty covers. Restriction
between their descent categories uses native prestack arrow descent.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true

namespace SquareKit.OriginalSiteStackification
open CategoryTheory Opposite Bicategory

universe u v r w
variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})
variable {X : C}

abbrev Data (R : Sieve X) := F.DescentData (fun p : R.arrows.category => p.obj.hom)

namespace Data
variable {R S T : Sieve X}

/-- Inclusion of the arrows of a smaller sieve. -/
abbrev index (h : S ≤ R) (p : S.arrows.category) : R.arrows.category :=
  ⟨p.obj, h _ p.property⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction selects the existing local objects, without an identity reindexing. -/
def restrict (h : S ≤ R) : Data F R ⥤ Data F S where
  obj D :=
    { obj i := D.obj (index h i)
      hom _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := D.hom (i₁ := index h i₁) (i₂ := index h i₂) q f₁ f₂ hf₁ hf₂
      pullHom_hom _ _ g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        D.pullHom_hom (i₁ := index h i₁) (i₂ := index h i₂) g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
      hom_self _ q i g hg := D.hom_self (i := index h i) q g hg
      hom_comp _ q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := D.hom_comp (i₁ := index h i₁) (i₂ := index h i₂) (i₃ := index h i₃) q f₁ f₂ f₃ hf₁ hf₂ hf₃ }
  map φ :=
    { hom i := φ.hom (index h i)
      comm _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := φ.comm (i₁ := index h i₁) (i₂ := index h i₂) q f₁ f₂ hf₁ hf₂ }

@[simp] theorem restrict_id : restrict F (le_refl R) = 𝟭 (Data F R) := rfl

@[simp] theorem restrict_comp (h : S ≤ R) (k : T ≤ S) :
    restrict F h ⋙ restrict F k = restrict F (k.trans h) := rfl

/-- Native restriction also applies the pseudofunctor's identity constraint. -/
def nativeRestrict (h : S ≤ R) : Data F R ⥤ Data F S :=
  Pseudofunctor.DescentData.pullFunctor F (p := 𝟙 X) (α := index h)
    (p' := fun _ => 𝟙 _) (fun _ => by simp [index])

/-- Native arrow descent applies to genuinely smaller covering sieves. -/
def nativeRestrictFullyFaithful (J : GrothendieckTopology C) [F.IsPrestack J]
    (h : S ≤ R) (hS : S ∈ J X) : (nativeRestrict F h).FullyFaithful :=
  Pseudofunctor.DescentData.fullyFaithfulPullFunctor F (J := J)
    (f := fun p : R.arrows.category => p.obj.hom)
    (f' := fun p : S.arrows.category => p.obj.hom)
    (α := index h) (p' := fun _ => 𝟙 _)
    (fun _ => Category.id_comp _) (by simpa only [Sieve.ofArrows_category] using hS)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The identity constraint compares native pullback with direct selection. -/
def nativeRestrictIso (h : S ≤ R) : nativeRestrict F h ≅ restrict F h :=
  Functor.isoWhiskerLeft (restrict F h)
    (Pseudofunctor.DescentData.pullFunctorIdIso F X) ≪≫ Functor.rightUnitor _

/-- Every arrow extends uniquely across a covering refinement. -/
def restrictFullyFaithful (J : GrothendieckTopology C) [F.IsPrestack J]
    (h : S ≤ R) (hS : S ∈ J X) : (restrict F h).FullyFaithful :=
  (nativeRestrictFullyFaithful F J h hS).ofIso (nativeRestrictIso F h)

/-- Descent retains invertibility of every fiber arrow. -/
def arrowIso [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] {R : Sieve X}
    {D E : Data F R} (f : D ⟶ E) : D ≅ E :=
  Pseudofunctor.DescentData.isoMk (fun i => asIso (f.hom i))
    (fun _ q _ _ f₁ f₂ hf₁ hf₂ => f.comm q f₁ f₂ hf₁ hf₂)

instance [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] {R : Sieve X}
    {D E : Data F R} (f : D ⟶ E) : IsIso f :=
  (show (arrowIso F f).hom = f from rfl) ▸ (arrowIso F f).isIso_hom

variable {Y : C} (k : Y ⟶ X)

/-- A pulled-back covering arrow retains its domain. -/
abbrev pullIndex (p : (R.pullback k).arrows.category) : R.arrows.category :=
  ⟨Over.mk (p.obj.hom ≫ k), p.property⟩

/-- Pullback of a sieve datum selects objects over the same local domains. -/
def pull : Data F R ⥤ Data F (R.pullback k) where
  obj D :=
    { obj i := D.obj (pullIndex k i)
      hom _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := D.hom (i₁ := pullIndex k i₁) (i₂ := pullIndex k i₂)
        (q ≫ k) f₁ f₂ (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₁)
        (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₂)
      pullHom_hom _ _ g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        D.pullHom_hom (i₁ := pullIndex k i₁) (i₂ := pullIndex k i₂)
          g (q ≫ k) (q' ≫ k) (by simp [← Category.assoc, hq]) f₁ f₂
          (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₁)
          (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₂) gf₁ gf₂ hgf₁ hgf₂
      hom_self _ q i g hg := D.hom_self (i := pullIndex k i) (q ≫ k) g
        (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hg)
      hom_comp _ q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
        D.hom_comp (i₁ := pullIndex k i₁) (i₂ := pullIndex k i₂) (i₃ := pullIndex k i₃)
          (q ≫ k) f₁ f₂ f₃
          (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₁)
          (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₂)
          (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₃) }
  map φ :=
    { hom i := φ.hom (pullIndex k i)
      comm _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := φ.comm (i₁ := pullIndex k i₁) (i₂ := pullIndex k i₂)
        (q ≫ k) f₁ f₂
        (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₁)
        (by simpa [Category.assoc] using congrArg (fun q => q ≫ k) hf₂) }

/-- Inclusion and base restriction commute without extra choices. -/
theorem restrict_pull (h : S ≤ R) :
    restrict F h ⋙ pull F k = pull F k ⋙ restrict F (Sieve.pullback_monotone k h) := rfl

/-- Identity pullback, compared on the unchanged original sieve. -/
theorem pull_id_obj (D : Data F R) :
    (restrict F (show R ≤ R.pullback (𝟙 X) by simp)).obj ((pull F (𝟙 X)).obj D) = D := by
  cases D
  dsimp [pull, restrict, pullIndex, index]
  congr! 12 <;> simp_all <;> subst_vars <;> rfl

/-- Equal sieves give the same data, independently of the inclusion proof. -/
theorem restrict_heq (e : S = R) (h : S ≤ R) (D : Data F R) :
    HEq ((restrict F h).obj D) D := by
  subst S
  rfl

/-- Base composition, compared on the same resulting sieve. -/
theorem pull_comp_obj {Z : C} (l : Z ⟶ Y) (D : Data F R) :
    (restrict F (Sieve.pullback_comp R).le).obj ((pull F l).obj ((pull F k).obj D)) =
      (pull F (l ≫ k)).obj D := by
  cases D
  dsimp [pull, restrict, pullIndex, index]
  congr! 1
  all_goals try simp_all only [Category.assoc]
  all_goals congr! 4
  all_goals try simp_all only [Category.assoc]
  all_goals subst_vars
  all_goals congr! 4
  all_goals try simp_all only
  all_goals subst_vars
  all_goals congr! 3
  all_goals simp_all only [Category.assoc]

/-- Equal-sieve restriction preserves the actual morphism. -/
theorem restrict_map_heq (e : S = R) (h : S ≤ R) {D E : Data F R} (f : D ⟶ E) :
    HEq ((restrict F h).map f) f := by
  subst S
  rfl


/-- Equality of objects and componentwise equality determine a descent morphism. -/
theorem hom_hext {D E D' E' : Data F R} (hD : D = D') (hE : E = E')
    (f : D ⟶ E) (g : D' ⟶ E') (h : ∀ i, HEq (f.hom i) (g.hom i)) : HEq f g := by
  subst D'
  subst E'
  exact heq_of_eq (Pseudofunctor.DescentData.hom_ext (fun i => eq_of_heq (h i)))

/-- Identity restriction preserves every descent arrow. -/
theorem pull_id_map {D E : Data F R} (f : D ⟶ E) : HEq ((pull F (𝟙 X)).map f) f := by
  apply (restrict_map_heq F (Sieve.pullback_id (S := R)).symm
    (show R ≤ R.pullback (𝟙 X) by simp) ((pull F (𝟙 X)).map f)).symm.trans
  apply hom_hext F (pull_id_obj F D) (pull_id_obj F E) _ f
  intro i
  dsimp [pull, restrict, pullIndex, index]
  congr! 1
  apply ObjectProperty.FullSubcategory.ext
  dsimp
  rw [Category.comp_id]
  cases i with
  | mk o ho => cases o; rfl

/-- Composed restrictions agree on all descent arrows. -/
theorem pull_comp_map {Z : C} (l : Z ⟶ Y) {D E : Data F R} (f : D ⟶ E) :
    HEq ((pull F l).map ((pull F k).map f)) ((pull F (l ≫ k)).map f) := by
  apply (restrict_map_heq F (Sieve.pullback_comp R) (Sieve.pullback_comp R).le
    ((pull F l).map ((pull F k).map f))).symm.trans
  apply hom_hext F (pull_comp_obj F k l D) (pull_comp_obj F k l E) _ _
  intro i
  dsimp [pull, restrict, pullIndex, index]
  congr! 1
  apply ObjectProperty.FullSubcategory.ext
  dsimp
  rw [Category.assoc]

/-- The identity lies over a member of a sieve. -/
abbrev identityIndex (i : R.arrows.category) : (R.pullback i.obj.hom).arrows.category :=
  ⟨Over.mk (𝟙 i.obj.left), by simpa using i.property⟩

@[simp] theorem pullIndex_identity (i : R.arrows.category) :
    pullIndex i.obj.hom (identityIndex i) = i := by
  apply ObjectProperty.FullSubcategory.ext
  dsimp [pullIndex, identityIndex]
  rw [Category.id_comp]
  cases i with
  | mk i hi => cases i; rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluate an arrow between pulled descent data at the chosen covering member. -/
def pullHomAt {D E : Data F R} (i : R.arrows.category)
    (f : (pull F i.obj.hom).obj D ⟶ (pull F i.obj.hom).obj E) : D.obj i ⟶ E.obj i :=
  eqToHom (by
    change D.obj i = D.obj (pullIndex i.obj.hom (identityIndex i))
    congr! 1
    exact (pullIndex_identity i).symm) ≫ f.hom (identityIndex i) ≫
  eqToHom (by
    change E.obj (pullIndex i.obj.hom (identityIndex i)) = E.obj i
    congr! 1
    exact pullIndex_identity i)

@[simp] theorem pullHomAt_map {D E : Data F R} (i : R.arrows.category) (f : D ⟶ E) :
    pullHomAt F i ((pull F i.obj.hom).map f) = f.hom i := by
  dsimp [pullHomAt, pull]
  symm
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  congr! 1
  exact (pullIndex_identity i).symm

/-- Component extraction differs from identity evaluation only by equality transport. -/
theorem pullHomAt_heq {D E : Data F R} (i : R.arrows.category)
    (f : (pull F i.obj.hom).obj D ⟶ (pull F i.obj.hom).obj E) :
    HEq (pullHomAt F i f) (f.hom (identityIndex i)) := by
  dsimp only [pullHomAt]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Local naturality compares a chosen component with its restriction to any smaller domain. -/
theorem localComponents_naturality {D E : Data F R}
    (g : ∀ i, D.obj i ⟶ E.obj i)
    (φ : ∀ i : R.arrows.category, (pull F i.obj.hom).obj D ⟶ (pull F i.obj.hom).obj E)
    (hφ : ∀ i j, (φ i).hom j = g (pullIndex i.obj.hom j))
    (i : R.arrows.category) {Z : C} (k : Z ⟶ i.obj.left) :
    let j : R.arrows.category := ⟨Over.mk (k ≫ i.obj.hom), R.downward_closed i.property k⟩
    (F.map k.op.toLoc).toFunctor.map (g i) ≫ E.hom (i₁ := i) (i₂ := j) (k ≫ i.obj.hom) k (𝟙 Z) rfl (by simp [j]) =
      D.hom (i₁ := i) (i₂ := j) (k ≫ i.obj.hom) k (𝟙 Z) rfl (by simp [j]) ≫ (F.map (𝟙 Z).op.toLoc).toFunctor.map (g j) := by
  let j : (R.pullback i.obj.hom).arrows.category :=
    ⟨Over.mk k, R.downward_closed i.property k⟩
  have h := (φ i).comm (i₁ := identityIndex i) (i₂ := j) k k (𝟙 Z)
    (by simp [identityIndex]) (by simp [j])
  rw [hφ, hφ] at h
  change (F.map k.op.toLoc).toFunctor.map (g (pullIndex i.obj.hom (identityIndex i))) ≫
      E.hom (i₁ := pullIndex i.obj.hom (identityIndex i)) (i₂ := pullIndex i.obj.hom j)
        (k ≫ i.obj.hom) k (𝟙 Z) (by simp [pullIndex, identityIndex]) (by simp [pullIndex, j]) =
    D.hom (i₁ := pullIndex i.obj.hom (identityIndex i)) (i₂ := pullIndex i.obj.hom j)
        (k ≫ i.obj.hom) k (𝟙 Z) (by simp [pullIndex, identityIndex]) (by simp [pullIndex, j]) ≫
      (F.map (𝟙 Z).op.toLoc).toFunctor.map (g (pullIndex i.obj.hom j)) at h
  dsimp only
  convert! h using 1 <;> congr! 2
  all_goals first
    | exact (pullIndex_identity i).symm
    | (congr! 1; exact (pullIndex_identity i).symm)

/-- Compatible components define a descent arrow when they do so over every sieve member. -/
def homOfLocalComponents {D E : Data F R}
    (g : ∀ i, D.obj i ⟶ E.obj i)
    (φ : ∀ i : R.arrows.category, (pull F i.obj.hom).obj D ⟶ (pull F i.obj.hom).obj E)
    (hφ : ∀ i j, (φ i).hom j = g (pullIndex i.obj.hom j)) : D ⟶ E where
  hom := g
  comm Z q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    let j : R.arrows.category := ⟨Over.mk q, by
      rw [← hf₁]
      exact R.downward_closed i₁.property f₁⟩
    have h (i : R.arrows.category) (k : Z ⟶ i.obj.left) (hk : k ≫ i.obj.hom = q) :
        (F.map k.op.toLoc).toFunctor.map (g i) ≫
            E.hom (i₁ := i) (i₂ := j) q k (𝟙 Z) hk (by simp [j]) =
          D.hom (i₁ := i) (i₂ := j) q k (𝟙 Z) hk (by simp [j]) ≫
            (F.map (𝟙 Z).op.toLoc).toFunctor.map (g j) := by
      subst hk
      exact localComponents_naturality F g φ hφ i k
    apply (cancel_mono (E.hom (i₁ := i₂) (i₂ := j) q f₂ (𝟙 Z) hf₂ (by simp [j]))).1
    rw [Category.assoc, E.hom_comp, h i₁ f₁ hf₁, Category.assoc, h i₂ f₂ hf₂,
      ← Category.assoc, D.hom_comp]

/-- The native pull functor with the same local domains. -/
def nativePull : Data F R ⥤ Data F (R.pullback k) :=
  Pseudofunctor.DescentData.pullFunctor F (p := k) (α := pullIndex k)
    (p' := fun _ => 𝟙 _) (fun _ => by simp [pullIndex])

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Direct selection and native pullback differ by identity restriction constraints. -/
def nativePullIso : nativePull F k (R := R) ≅ pull F k :=
  NatIso.ofComponents (fun D => Pseudofunctor.DescentData.isoMk
    (fun i => (Cat.Hom.toNatIso (F.mapId _)).app (D.obj (pullIndex k i))) (by
      intro Z q i₁ i₂ f₁ f₂ hf₁ hf₂
      subst q
      dsimp [nativePull, pull, Pseudofunctor.DescentData.pullFunctor,
        Pseudofunctor.DescentData.pullFunctorObj]
      rw [Pseudofunctor.DescentData.pullFunctorObjHom_eq
        (F := F) (p := k) (α := pullIndex k) (p' := fun _ => 𝟙 _)
        (fun _ => by simp [pullIndex]) D (f₁ ≫ i₁.obj.hom) f₁ f₂
        ((f₁ ≫ i₁.obj.hom) ≫ k) f₁ f₂ rfl hf₂ rfl
        (Category.comp_id _) (Category.comp_id _)]
      simp [Pseudofunctor.mapComp'_id_comp_inv_app_assoc,
        Pseudofunctor.mapComp'_id_comp_hom_app, ← Functor.map_comp]))
    (fun {D E} f => by
      ext i
      exact (F.mapId _).hom.toNatTrans.naturality (f.hom (pullIndex k i)))

/-- Canonical descent commutes with base change, retaining the input coherence. -/
def canonicalPullIso :
    F.toDescentData (fun p : R.arrows.category => p.obj.hom) ⋙ pull F k ≅
      (F.map k.op.toLoc).toFunctor ⋙
        F.toDescentData (fun p : (R.pullback k).arrows.category => p.obj.hom) :=
  (Functor.isoWhiskerLeft _ (nativePullIso F k)).symm ≪≫
    Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F
      (p := k) (α := pullIndex k) (p' := fun _ => 𝟙 _) (fun _ => by simp [pullIndex])

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison is the original pseudofunctor compositor at each covering arrow. -/
theorem canonicalPullIso_hom (a : F.obj (.mk (op X)))
    (i : (R.pullback k).arrows.category) :
    ((canonicalPullIso F k (R := R)).hom.app a).hom i =
      (F.mapComp' k.op.toLoc i.obj.hom.op.toLoc (i.obj.hom ≫ k).op.toLoc
        (by simp)).hom.toNatTrans.app a := by
  dsimp [canonicalPullIso, nativePullIso,
    Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso]
  rw [F.isoMapOfCommSq_eq _ (i.obj.hom ≫ k).op.toLoc (by simp)]
  simp [Pseudofunctor.mapComp'_comp_id_inv_app]

/-- The inverse comparison is the inverse input compositor. -/
theorem canonicalPullIso_inv (a : F.obj (.mk (op X)))
    (i : (R.pullback k).arrows.category) :
    ((canonicalPullIso F k (R := R)).inv.app a).hom i =
      (F.mapComp' k.op.toLoc i.obj.hom.op.toLoc (i.obj.hom ≫ k).op.toLoc
        (by simp)).inv.toNatTrans.app a := by
  apply (cancel_mono ((F.mapComp' k.op.toLoc i.obj.hom.op.toLoc
    (i.obj.hom ≫ k).op.toLoc (by simp)).hom.toNatTrans.app a)).mp
  dsimp only [Functor.comp_obj, pull, Pseudofunctor.toDescentData,
    Pseudofunctor.DescentData.ofObj]
  rw [Cat.Hom.inv_hom_id_toNatTrans_app]
  have e := congrArg (fun φ => φ.hom i) ((canonicalPullIso F k (R := R)).inv_hom_id_app a)
  dsimp only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at e
  rwa [canonicalPullIso_hom] at e

/-- Equality transport acts componentwise on descent arrows. -/
@[simp] theorem eqToHom_hom {D E : Data F R} (e : D = E) (i : R.arrows.category) :
    (eqToHom e).hom i = eqToHom (congrArg (fun D : Data F R => D.obj i) e) := by
  subst E
  rfl

/-- Evaluation remembers the actual local object and every local arrow. -/
def evaluation (i : R.arrows.category) : Data F R ⥤ F.obj (.mk (op i.obj.left)) where
  obj D := D.obj i
  map f := f.hom i

/-- Pull along a covering member using that same member as every source index. -/
def constantPull (i : R.arrows.category) : Data F R ⥤ Data F (R.pullback i.obj.hom) :=
  Pseudofunctor.DescentData.pullFunctor F (p := i.obj.hom) (α := fun _ => i)
    (p' := fun j => j.obj.hom) (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Constant-index pullback is canonical descent of the selected local object. -/
def constantPullIso (i : R.arrows.category) :
    evaluation F i ⋙ F.toDescentData
      (fun j : (R.pullback i.obj.hom).arrows.category => j.obj.hom) ≅ constantPull F i :=
  NatIso.ofComponents (fun D => Pseudofunctor.DescentData.isoMk
    (fun _ => Iso.refl _) (by
      intro Z q j₁ j₂ f₁ f₂ hf₁ hf₂
      subst q
      dsimp [constantPull, evaluation, Pseudofunctor.toDescentData,
        Pseudofunctor.DescentData.pullFunctor, Pseudofunctor.DescentData.pullFunctorObj]
      rw [Pseudofunctor.DescentData.pullFunctorObjHom_eq
        (F := F) (f := fun j : R.arrows.category => j.obj.hom)
        (f' := fun j : (R.pullback i.obj.hom).arrows.category => j.obj.hom)
        (p := i.obj.hom) (α := fun _ => i) (p' := fun j => j.obj.hom)
        (fun _ => rfl) D (f₁ ≫ j₁.obj.hom) f₁ f₂
        ((f₁ ≫ j₁.obj.hom) ≫ i.obj.hom) (f₁ ≫ j₁.obj.hom) (f₁ ≫ j₁.obj.hom)
        rfl hf₂ rfl rfl hf₂]
      simp [D.hom_self]))
    (fun f => by ext j; simp [evaluation, constantPull])

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A descent presentation is locally the canonical descent of each of its objects. -/
def localIso (D : Data F R) (i : R.arrows.category) :
    (F.toDescentData (fun j : (R.pullback i.obj.hom).arrows.category => j.obj.hom)).obj (D.obj i) ≅
      (pull F i.obj.hom).obj D :=
  (constantPullIso F i).app D ≪≫
    (Pseudofunctor.DescentData.pullFunctorIso F
      (f := fun j : R.arrows.category => j.obj.hom)
      (f' := fun j : (R.pullback i.obj.hom).arrows.category => j.obj.hom)
      (p := i.obj.hom) (α := fun _ => i) (p' := fun j => j.obj.hom)
      (fun _ => rfl) (β := pullIndex i.obj.hom) (p'' := fun _ => 𝟙 _)
      (fun _ => by simp [pullIndex])).app D ≪≫ (nativePullIso F i.obj.hom).app D

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The local comparison is the original descent transition followed by identity restriction. -/
theorem localIso_hom (D : Data F R) (i : R.arrows.category)
    (j : (R.pullback i.obj.hom).arrows.category) :
    (localIso F D i).hom.hom j =
      D.hom (i₁ := i) (i₂ := pullIndex i.obj.hom j)
        (j.obj.hom ≫ i.obj.hom) j.obj.hom (𝟙 j.obj.left) rfl (by simp [pullIndex]) ≫
      (F.mapId (.mk (op j.obj.left))).hom.toNatTrans.app (D.obj (pullIndex i.obj.hom j)) := by
  change (𝟙 _) ≫ _ ≫ _ = _
  simp only [Category.id_comp]
  rfl

end Data

/-- An object presented by descent on one original covering sieve. -/
structure Presentation (J : GrothendieckTopology C) (X : C) where
  sieve : Sieve X
  covering : sieve ∈ J X
  datum : Data F sieve

namespace Presentation
variable {F} {J : GrothendieckTopology C}
variable (A B D : Presentation F J X)

/-- Arrows are actual descent arrows on a fixed common covering sieve. -/
abbrev Hom :=
  (Data.restrict F (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve)).obj A.datum ⟶
    (Data.restrict F (inf_le_right : A.sieve ⊓ B.sieve ≤ B.sieve)).obj B.datum

/-- Observe an arrow on a finer common sieve. -/
def observe {A B : Presentation F J X} (f : Hom A B) {Q : Sieve X}
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) :
    (Data.restrict F hA).obj A.datum ⟶ (Data.restrict F hB).obj B.datum :=
  (Data.restrict F (le_inf hA hB)).map f

@[simp] theorem observe_observe {A B : Presentation F J X} (f : Hom A B)
    {Q Q' : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (h : Q' ≤ Q) :
    (Data.restrict F h).map (observe f hA hB) = observe f (h.trans hA) (h.trans hB) := rfl

/-- Covering observations determine arrows. -/
theorem observe_injective [F.IsPrestack J] {A B : Presentation F J X}
    {Q : Sieve X} (hQ : Q ∈ J X) (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) :
    Function.Injective (fun f : Hom A B => observe f hA hB) :=
  fun _ _ e => (Data.restrictFullyFaithful F J (le_inf hA hB) hQ).map_injective e

/-- Identity as a descent arrow on the self-intersection. -/
def identity : Hom A A := 𝟙 _

/-- Compose on the triple intersection and extend uniquely to the endpoint intersection. -/
def compose [F.IsPrestack J] (f : Hom A B) (g : Hom B D) : Hom A D :=
  (Data.restrictFullyFaithful F J
    (inf_le_left : (A.sieve ⊓ D.sieve) ⊓ B.sieve ≤ A.sieve ⊓ D.sieve)
    (J.intersection_covering (J.intersection_covering A.covering D.covering) B.covering)).preimage
      (observe f (inf_le_left.trans inf_le_left) inf_le_right ≫
        observe g inf_le_right (inf_le_left.trans inf_le_right))

/-- Composition can be checked on every common refinement of the three objects. -/
theorem observe_compose [F.IsPrestack J] (f : Hom A B) (g : Hom B D)
    {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (hD : Q ≤ D.sieve) :
    observe (compose A B D f g) hA hD = observe f hA hB ≫ observe g hB hD := by
  have e :
      observe (compose A B D f g) (Q := (A.sieve ⊓ D.sieve) ⊓ B.sieve)
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) =
      observe f (inf_le_left.trans inf_le_left) inf_le_right ≫
        observe g inf_le_right (inf_le_left.trans inf_le_right) :=
    (Data.restrictFullyFaithful F J
      (inf_le_left : (A.sieve ⊓ D.sieve) ⊓ B.sieve ≤ A.sieve ⊓ D.sieve)
      (J.intersection_covering (J.intersection_covering A.covering D.covering) B.covering)).map_preimage _
  have e' := congrArg ((Data.restrict F (le_inf (le_inf hA hD) hB)).map) e
  ext i
  exact congrArg (fun φ => φ.hom i) e'

@[simp] theorem observe_identity {Q : Sieve X} (hA : Q ≤ A.sieve) :
    observe (identity A) hA hA = 𝟙 ((Data.restrict F hA).obj A.datum) :=
  (Data.restrict F (le_inf hA hA)).map_id _

@[simp] theorem identity_compose [F.IsPrestack J] (f : Hom A B) :
    compose A A B (identity A) f = f := by
  apply observe_injective (J.intersection_covering A.covering B.covering)
    (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve) inf_le_right
  dsimp only
  rw [observe_compose A A B _ _ inf_le_left inf_le_left inf_le_right,
    observe_identity, Category.id_comp]

@[simp] theorem compose_identity [F.IsPrestack J] (f : Hom A B) :
    compose A B B f (identity B) = f := by
  apply observe_injective (J.intersection_covering A.covering B.covering)
    (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve) inf_le_right
  dsimp only
  rw [observe_compose A B B _ _ inf_le_left inf_le_right inf_le_right,
    observe_identity, Category.comp_id]

theorem compose_assoc [F.IsPrestack J] (E : Presentation F J X)
    (f : Hom A B) (g : Hom B D) (k : Hom D E) :
    compose A D E (compose A B D f g) k = compose A B E f (compose B D E g k) := by
  let Q := ((A.sieve ⊓ B.sieve) ⊓ D.sieve) ⊓ E.sieve
  have hA : Q ≤ A.sieve := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hB : Q ≤ B.sieve := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hD : Q ≤ D.sieve := inf_le_left.trans inf_le_right
  have hE : Q ≤ E.sieve := inf_le_right
  have hQ : Q ∈ J X := J.intersection_covering
    (J.intersection_covering (J.intersection_covering A.covering B.covering) D.covering) E.covering
  apply observe_injective hQ hA hE
  dsimp only
  rw [observe_compose A D E _ _ hA hD hE, observe_compose A B E _ _ hA hB hE,
    observe_compose A B D _ _ hA hB hD, observe_compose B D E _ _ hB hD hE,
    Category.assoc]

instance [F.IsPrestack J] : Category (Presentation F J X) where
  Hom := Hom
  id := identity
  comp {A B D} := compose A B D
  id_comp {A B} := identity_compose A B
  comp_id {A B} := compose_identity A B
  assoc {A B D E} := compose_assoc A B D E

variable [F.IsPrestack J]

@[simp] theorem observe_id {Q : Sieve X} (hA : Q ≤ A.sieve) :
    observe (𝟙 A) hA hA = 𝟙 ((Data.restrict F hA).obj A.datum) := observe_identity A hA

theorem observe_comp (f : A ⟶ B) (g : B ⟶ D) {Q : Sieve X}
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (hD : Q ≤ D.sieve) :
    observe (A := A) (B := D) (@CategoryStruct.comp (Presentation F J X) _ A B D f g) hA hD = observe f hA hB ≫ observe g hB hD :=
  observe_compose A B D f g hA hB hD

/-- Inverse retains every local automorphism. -/
def inverse [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] (f : A ⟶ B) : B ⟶ A :=
  (Data.arrowIso F (observe f (Q := B.sieve ⊓ A.sieve) inf_le_right inf_le_left)).inv

@[simp] theorem observe_inverse [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]
    (f : A ⟶ B) {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) :
    observe (inverse A B f) hB hA = (Data.arrowIso F (observe f hA hB)).inv := by
  ext i
  rfl

instance [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] : IsGroupoid (Presentation F J X) where
  all_isIso {A B} f := by
    refine ⟨⟨inverse A B f, ?_, ?_⟩⟩
    · apply observe_injective (J.intersection_covering A.covering B.covering)
        (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve) inf_le_left
      dsimp only
      rw [observe_comp A B A _ _ inf_le_left inf_le_right inf_le_left,
        observe_inverse, observe_id]
      exact (Data.arrowIso F _).hom_inv_id
    · apply observe_injective (J.intersection_covering A.covering B.covering)
        (inf_le_right : A.sieve ⊓ B.sieve ≤ B.sieve) inf_le_right
      dsimp only
      rw [observe_comp B A B _ _ inf_le_right inf_le_left inf_le_right,
        observe_inverse, observe_id]
      exact (Data.arrowIso F _).inv_hom_id

variable {Y : C} (k : Y ⟶ X)

/-- Restrict a presentation along an arbitrary original-site arrow. -/
abbrev pullObj : Presentation F J Y where
  sieve := A.sieve.pullback k
  covering := J.pullback_stable k A.covering
  datum := (Data.pull F k).obj A.datum

/-- Local arrows restrict by selecting their components over the composite arrows. -/
def pullMap (f : A ⟶ B) : pullObj A k ⟶ pullObj B k := (Data.pull F k).map f

/-- Base restriction of the constructed fibers. -/
def restriction : Presentation F J X ⥤ Presentation F J Y where
  obj A := pullObj A k
  map {A B} f := pullMap A B k f
  map_id A := by
    apply observe_injective (J.pullback_stable k A.covering) (le_refl _) (le_refl _)
    dsimp only
    rw [observe_id]
    ext i
    rfl
  map_comp {A B D} f g := by
    let Q := (A.sieve ⊓ D.sieve) ⊓ B.sieve
    have hA : Q ≤ A.sieve := inf_le_left.trans inf_le_left
    have hB : Q ≤ B.sieve := inf_le_right
    have hD : Q ≤ D.sieve := inf_le_left.trans inf_le_right
    have hQ : Q ∈ J X := J.intersection_covering
      (J.intersection_covering A.covering D.covering) B.covering
    apply observe_injective (J.pullback_stable k hQ)
      (Sieve.pullback_monotone k hA) (Sieve.pullback_monotone k hD)
    dsimp only
    rw [observe_comp (pullObj A k) (pullObj B k) (pullObj D k) _ _
      (Sieve.pullback_monotone k hA) (Sieve.pullback_monotone k hB) (Sieve.pullback_monotone k hD)]
    ext i
    exact congrArg (fun φ => φ.hom (Data.pullIndex k i)) (observe_comp A B D f g hA hB hD)


/-- Extend a descent arrow from any common covering sieve. -/
def liftHom {Q : Sieve X} (hQ : Q ∈ J X) (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (f : (Data.restrict F hA).obj A.datum ⟶ (Data.restrict F hB).obj B.datum) : A ⟶ B :=
  (Data.restrictFullyFaithful F J (le_inf hA hB) hQ).preimage f

@[simp] theorem observe_liftHom {Q : Sieve X} (hQ : Q ∈ J X)
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (f : (Data.restrict F hA).obj A.datum ⟶ (Data.restrict F hB).obj B.datum) :
    observe (liftHom A B hQ hA hB f) hA hB = f :=
  (Data.restrictFullyFaithful F J (le_inf hA hB) hQ).map_preimage
    (X := (Data.restrict F (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve)).obj A.datum)
    (Y := (Data.restrict F (inf_le_right : A.sieve ⊓ B.sieve ≤ B.sieve)).obj B.datum) f

/-- Compatible local isomorphisms determine an isomorphism of presentations. -/
def isoOfData {Q : Sieve X} (hQ : Q ∈ J X) (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (e : (Data.restrict F hA).obj A.datum ≅ (Data.restrict F hB).obj B.datum) : A ≅ B where
  hom := liftHom A B hQ hA hB e.hom
  inv := liftHom B A hQ hB hA e.inv
  hom_inv_id := by
    apply observe_injective hQ hA hA
    dsimp only
    rw [observe_comp A B A _ _ hA hB hA, observe_liftHom, observe_liftHom, observe_id]
    exact e.hom_inv_id
  inv_hom_id := by
    apply observe_injective hQ hB hB
    dsimp only
    rw [observe_comp B A B _ _ hB hA hB, observe_liftHom, observe_liftHom, observe_id]
    exact e.inv_hom_id

omit [F.IsPrestack J] in
/-- Identity base restriction retains the presentation. -/
theorem pullObj_id : pullObj A (𝟙 X) = A := by
  cases A with
  | mk R hR D =>
    dsimp only [pullObj]
    rw [Presentation.mk.injEq]
    refine ⟨Sieve.pullback_id, ?_⟩
    exact (Data.restrict_heq F (Sieve.pullback_id (S := R)).symm
      (show R ≤ R.pullback (𝟙 X) by simp) ((Data.pull F (𝟙 X)).obj D)).symm.trans
        (heq_of_eq (Data.pull_id_obj F D))

omit [F.IsPrestack J] in
/-- Successive substitutions retain the composite descent presentation. -/
theorem pullObj_comp {Z : C} (l : Z ⟶ Y) : pullObj (pullObj A k) l = pullObj A (l ≫ k) := by
  cases A with
  | mk R hR D =>
    dsimp only [pullObj]
    rw [Presentation.mk.injEq]
    refine ⟨(Sieve.pullback_comp R).symm, ?_⟩
    exact (Data.restrict_heq F (Sieve.pullback_comp R) (Sieve.pullback_comp R).le
      ((Data.pull F l).obj ((Data.pull F k).obj D))).symm.trans
        (heq_of_eq (Data.pull_comp_obj F k l D))

/-- Identity restriction is the identity on objects and all arrows. -/
theorem restriction_id : restriction (F := F) (J := J) (𝟙 X) = 𝟭 (Presentation F J X) :=
  CategoryTheory.Functor.hext pullObj_id (fun _ _ f => Data.pull_id_map F f)

/-- Base restriction is functorial on the full presentation categories. -/
theorem restriction_comp {Z : C} (l : Z ⟶ Y) :
    restriction (F := F) (J := J) k ⋙ restriction l = restriction (l ≫ k) :=
  CategoryTheory.Functor.hext (fun A => pullObj_comp A k l)
    (fun _ _ f => Data.pull_comp_map F k l f)

/-- An empty original cover supplies the missing empty descent object. -/
def empty (h : (⊥ : Sieve X) ∈ J X) : Presentation F J X where
  sieve := ⊥
  covering := h
  datum :=
    { obj i := False.elim i.property
      hom _ _ i _ _ _ _ _ := False.elim i.property
      pullHom_hom _ _ _ _ _ _ i _ _ _ _ _ _ _ _ _ := False.elim i.property
      hom_self _ _ i _ _ := False.elim i.property
      hom_comp _ _ i _ _ _ _ _ _ _ _ := False.elim i.property }

/-- Empty-cover descent forces uniqueness of every arrow in the completed fiber. -/
theorem hom_subsingleton_of_empty (h : (⊥ : Sieve X) ∈ J X) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  apply observe_injective h bot_le bot_le
  ext i
  exact False.elim i.property

/-- Every presentation is uniquely isomorphic to the empty-cover object. -/
def emptyIso (h : (⊥ : Sieve X) ∈ J X) : A ≅ empty (F := F) h :=
  isoOfData A _ h bot_le bot_le
    (Pseudofunctor.DescentData.isoMk (fun i => False.elim i.property)
      (fun _ _ i _ _ _ _ _ => False.elim i.property))

/-- Equality transport is visible on every common refinement. -/
theorem observe_eqToHom (e : A = B) {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) :
    observe (@eqToHom (Presentation F J X) _ A B e) hA hB = eqToHom (by subst B; rfl) := by
  subst B
  exact observe_id A hA

/-- Extending an arrow also recovers it on every finer common sieve. -/
theorem observe_liftHom_refine {Q Q' : Sieve X} (hQ : Q ∈ J X)
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (h : Q' ≤ Q)
    (f : (Data.restrict F hA).obj A.datum ⟶ (Data.restrict F hB).obj B.datum) :
    observe (liftHom A B hQ hA hB f) (h.trans hA) (h.trans hB) = (Data.restrict F h).map f := by
  ext i
  exact congrArg (fun φ => φ.hom (Data.index h i)) (observe_liftHom A B hQ hA hB f)

/-- Restrictions along any covering sieve detect every arrow of presentations. -/
theorem restriction_jointly_faithful {R : Sieve X} (hR : R ∈ J X)
    {f g : A ⟶ B}
    (h : ∀ i : R.arrows.category,
      (restriction i.obj.hom).map f = (restriction i.obj.hom).map g) : f = g := by
  let Q := (A.sieve ⊓ B.sieve) ⊓ R
  have hA : Q ≤ A.sieve := inf_le_left.trans inf_le_left
  have hB : Q ≤ B.sieve := inf_le_left.trans inf_le_right
  apply observe_injective
    (J.intersection_covering (J.intersection_covering A.covering B.covering) hR) hA hB
  ext i
  let j : R.arrows.category := ⟨i.obj, i.property.2⟩
  let e : ((A.sieve.pullback i.obj.hom) ⊓ (B.sieve.pullback i.obj.hom)).arrows.category :=
    ⟨Over.mk (𝟙 i.obj.left), by
      change A.sieve (𝟙 _ ≫ i.obj.hom) ∧ B.sieve (𝟙 _ ≫ i.obj.hom)
      simpa using i.property.1⟩
  have he := congrArg (fun φ => φ.hom e) (h j)
  have ei : Data.pullIndex (R := A.sieve ⊓ B.sieve) i.obj.hom e = Data.index (inf_le_left : Q ≤ A.sieve ⊓ B.sieve) i := by
    apply ObjectProperty.FullSubcategory.ext
    dsimp [Data.pullIndex, Data.index, e]
    rw [Category.id_comp]
    cases i with
    | mk i hi => cases i; rfl
  change f.hom (Data.pullIndex (R := A.sieve ⊓ B.sieve) i.obj.hom e) = g.hom (Data.pullIndex (R := A.sieve ⊓ B.sieve) i.obj.hom e) at he
  rw [ei] at he
  exact he

/-- Equal presentation arrows have equal components at the same original-site arrow. -/
theorem component_heq {A' B' : Presentation F J X} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f g)
    (i : (A.sieve ⊓ B.sieve).arrows.category)
    (j : (A'.sieve ⊓ B'.sieve).arrows.category) (hij : i.obj = j.obj) :
    HEq (f.hom i) (g.hom j) := by
  subst A' B'
  have hi : i = j := ObjectProperty.FullSubcategory.ext hij
  subst j
  have hf := eq_of_heq h
  subst g
  rfl

/-- Read a local arrow at any member of a common sieve. -/
def localComponent {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (i : Q.arrows.category)
    (f : (restriction i.obj.hom).obj A ⟶ (restriction i.obj.hom).obj B) :
    A.datum.obj (Data.index hA i) ⟶ B.datum.obj (Data.index hB i) :=
  Data.pullHomAt F (D := (Data.restrict F hA).obj A.datum)
    (E := (Data.restrict F hB).obj B.datum) i
    (observe f (Sieve.pullback_monotone i.obj.hom hA)
    (Sieve.pullback_monotone i.obj.hom hB))

@[simp] theorem localComponent_map {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (i : Q.arrows.category) (f : A ⟶ B) :
    localComponent A B hA hB i ((restriction i.obj.hom).map f) = (observe f hA hB).hom i :=
  Data.pullHomAt_map F i (observe f hA hB)

end Presentation
variable (J : GrothendieckTopology C) [F.IsPrestack J]

/-- A global object gives its canonical descent presentation on the maximal sieve. -/
abbrev unitObj (a : F.obj (.mk (op X))) : Presentation F J X where
  sieve := ⊤
  covering := J.top_mem X
  datum := (F.toDescentData (fun p : (⊤ : Sieve X).arrows.category => p.obj.hom)).obj a

/-- Every chosen local object presents the restriction along its covering member. -/
def localUnitIso (A : Presentation F J X) (i : A.sieve.arrows.category) :
    unitObj F J (A.datum.obj i) ≅ (Presentation.restriction i.obj.hom).obj A :=
  Presentation.isoOfData _ _ (J.pullback_stable i.obj.hom A.covering) le_top (le_refl _)
    (Data.localIso F A.datum i)

/-- The local comparison retains the original descent arrow on every finer sieve. -/
theorem localUnitIso_hom_component (A : Presentation F J X) (i : A.sieve.arrows.category)
    {Q : Sieve i.obj.left} (hQ : Q ≤ A.sieve.pullback i.obj.hom) (j : Q.arrows.category) :
    (Presentation.observe (localUnitIso F J A i).hom le_top hQ).hom j =
      (Data.localIso F A.datum i).hom.hom (Data.index hQ j) := by
  exact congrArg (fun f => f.hom j)
    (Presentation.observe_liftHom_refine (unitObj F J (A.datum.obj i))
      (Presentation.pullObj A i.obj.hom) (J.pullback_stable i.obj.hom A.covering)
      le_top (le_refl _) hQ (Data.localIso F A.datum i).hom)

/-- Restricting a local comparison evaluates the same transition at the composite arrow. -/
theorem localUnitIso_pull_hom_component (A : Presentation F J X)
    (i : A.sieve.arrows.category) {Y : C} (k : Y ⟶ i.obj.left)
    {Q : Sieve Y} (hQ : Q ≤ (A.sieve.pullback i.obj.hom).pullback k)
    (j : Q.arrows.category) :
    (Presentation.observe ((Presentation.restriction k).map (localUnitIso F J A i).hom)
      (by simp [Presentation.restriction]) hQ).hom j =
      (Data.localIso F A.datum i).hom.hom (Data.pullIndex k (Data.index hQ j)) :=
  localUnitIso_hom_component F J A i (le_refl _) (Data.pullIndex k (Data.index hQ j))

/-- The actual unit maps each arrow by all its restrictions. -/
def unitMap {a b : F.obj (.mk (op X))} (f : a ⟶ b) : unitObj F J a ⟶ unitObj F J b :=
  { hom i := (F.map i.obj.hom.op.toLoc).toFunctor.map f
    comm _ q _ _ f₁ f₂ hf₁ hf₂ :=
      ((F.toDescentData (fun p : (⊤ ⊓ ⊤ : Sieve X).arrows.category => p.obj.hom)).map f).comm
        q f₁ f₂ hf₁ hf₂ }

/-- The corrected input embeds into its descent presentations. -/
def unitFunctor : F.obj (.mk (op X)) ⥤ Presentation F J X where
  obj := unitObj F J
  map := unitMap F J
  map_id a := by
    apply Presentation.observe_injective (J.top_mem X)
      (le_refl (⊤ : Sieve X)) (le_refl (⊤ : Sieve X))
    dsimp only
    rw [Presentation.observe_id]
    ext i
    exact (F.map i.obj.hom.op.toLoc).toFunctor.map_id a
  map_comp {a b c} f g := by
    apply Presentation.observe_injective (J.top_mem X)
      (le_refl (⊤ : Sieve X)) (le_refl (⊤ : Sieve X))
    dsimp only
    rw [Presentation.observe_comp (unitObj F J a) (unitObj F J b) (unitObj F J c)
      _ _ (le_refl _) (le_refl _) (le_refl _)]
    ext i
    exact (F.map i.obj.hom.op.toLoc).toFunctor.map_comp f g

/-- Full faithfulness belongs to the object-completion unit. -/
def unitFullyFaithful : (unitFunctor F J (X := X)).FullyFaithful where
  preimage f := (F.fullyFaithfulToDescentData (J := J)
    (fun p : (⊤ ⊓ ⊤ : Sieve X).arrows.category => p.obj.hom)
    (by simpa only [Sieve.ofArrows_category, inf_idem] using J.top_mem X)).preimage f
  map_preimage f := by
    have e := (F.fullyFaithfulToDescentData (J := J)
      (fun p : (⊤ ⊓ ⊤ : Sieve X).arrows.category => p.obj.hom)
      (by simpa only [Sieve.ofArrows_category, inf_idem] using J.top_mem X)).map_preimage f
    exact e
  preimage_map f :=
    (F.fullyFaithfulToDescentData (J := J)
      (fun p : (⊤ ⊓ ⊤ : Sieve X).arrows.category => p.obj.hom)
      (by simpa only [Sieve.ofArrows_category, inf_idem] using J.top_mem X)).preimage_map f

/-- The presentation fibers form a strict category-valued presheaf. -/
def presentationFunctor : Cᵒᵖ ⥤ Cat.{max u v r, max u v r w} where
  obj X := Cat.of (Presentation F J X.unop)
  map f := (Presentation.restriction (F := F) (J := J) f.unop).toCatHom
  map_id X := by
    apply Cat.Hom.ext
    exact Presentation.restriction_id
  map_comp f g := by
    apply Cat.Hom.ext
    exact (Presentation.restriction_comp (F := F) (J := J) f.unop g.unop).symm

/-- Descent presentations as a native pseudofunctor, retaining all local arrows. -/
def presentationPseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w} :=
  (presentationFunctor F J).toPseudofunctor'

/-- Canonical descent on every original covering sieve detects all arrows. -/
theorem toDescentDataFaithful (R : Sieve X) (hR : R ∈ J X) :
    ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).Faithful where
  map_injective {A B} {f g} h := by
    apply Presentation.restriction_jointly_faithful A B hR
    intro i
    exact congrArg (fun φ => φ.hom i) h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A compatible arrow of canonical descent restricts to its component on a refined member. -/
theorem descentHom_restrict_heq (R : Sieve X) (A B : Presentation F J X)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B)
    (i : R.arrows.category) {Y : C} (k : Y ⟶ i.obj.left) :
    HEq ((Presentation.restriction k).map (h.hom i))
      (h.hom ⟨Over.mk (k ≫ i.obj.hom), R.downward_closed i.property k⟩) := by
  let j : R.arrows.category := ⟨Over.mk (k ≫ i.obj.hom), R.downward_closed i.property k⟩
  have hc := h.comm (i₁ := i) (i₂ := j) (k ≫ i.obj.hom) k (𝟙 Y) rfl (by simp [j])
  simp [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
    Pseudofunctor.mapComp', PrelaxFunctor.map₂_eqToHom,
    presentationPseudofunctor, presentationFunctor, Functor.toPseudofunctor',
    ] at hc
  have he := HEq.trans (comp_eqToHom_heq _ _).symm
    ((heq_of_eq hc).trans (eqToHom_comp_heq _ _))
  have hi := Functor.congr_hom (Presentation.restriction_id (F := F) (J := J)) (h.hom j)
  have hi' := (conj_eqToHom_iff_heq _ _
    (Functor.congr_obj (Presentation.restriction_id (F := F) (J := J)) _)
    (Functor.congr_obj (Presentation.restriction_id (F := F) (J := J)) _)).1 hi
  exact he.trans hi'

/-- Observe a compatible descent arrow on a common sieve over one member. -/
def descentHomLocalFamily (R Q : Sieve X) (A B : Presentation F J X)
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B)
    (i : R.arrows.category) :
    (Data.pull F i.obj.hom).obj ((Data.restrict F hA).obj A.datum) ⟶
      (Data.pull F i.obj.hom).obj ((Data.restrict F hB).obj B.datum) :=
  Presentation.observe (h.hom i)
    (Sieve.pullback_monotone i.obj.hom hA) (Sieve.pullback_monotone i.obj.hom hB)

/-- Compatibility of native descent arrows gives compatibility of all extracted components. -/
theorem descentHomLocalFamily_compatible (R Q : Sieve X) (A B : Presentation F J X)
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (hR : Q ≤ R)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B)
    (i : R.arrows.category) (j : (Q.pullback i.obj.hom).arrows.category) :
    (descentHomLocalFamily F J R Q A B hA hB h i).hom j =
      Data.pullHomAt F (Data.pullIndex i.obj.hom j)
        (descentHomLocalFamily F J R Q A B hA hB h (Data.index hR (Data.pullIndex i.obj.hom j))) := by
  let φ := descentHomLocalFamily F J R Q A B hA hB h
  let i' := Data.pullIndex i.obj.hom j
  have hf := descentHom_restrict_heq F J R A B h i j.obj.hom
  let s := Data.index (le_inf
    (Sieve.pullback_monotone j.obj.hom (Sieve.pullback_monotone i.obj.hom hA))
    (Sieve.pullback_monotone j.obj.hom (Sieve.pullback_monotone i.obj.hom hB)))
    (Data.identityIndex j)
  let t := Data.index (le_inf (Sieve.pullback_monotone i'.obj.hom hA)
    (Sieve.pullback_monotone i'.obj.hom hB)) (Data.identityIndex i')
  have hc := Presentation.component_heq
    (Presentation.pullObj (Presentation.pullObj A i.obj.hom) j.obj.hom)
    (Presentation.pullObj (Presentation.pullObj B i.obj.hom) j.obj.hom)
    (Presentation.pullObj_comp A i.obj.hom j.obj.hom)
    (Presentation.pullObj_comp B i.obj.hom j.obj.hom) hf s t rfl
  apply eq_of_heq
  apply (heq_of_eq (Data.pullHomAt_map F j (φ i)).symm).trans
  apply (Data.pullHomAt_heq F j ((Data.pull F j.obj.hom).map (φ i))).trans
  exact hc.trans (Data.pullHomAt_heq F i' (φ (Data.index hR i'))).symm

/-- Compatible local arrows assemble into native descent on a common sieve. -/
def descentHomDatum (R Q : Sieve X) (A B : Presentation F J X)
    (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) (hR : Q ≤ R)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B) :
    (Data.restrict F hA).obj A.datum ⟶ (Data.restrict F hB).obj B.datum :=
  Data.homOfLocalComponents F
    (fun i => Data.pullHomAt F i (descentHomLocalFamily F J R Q A B hA hB h (Data.index hR i)))
    (fun i => descentHomLocalFamily F J R Q A B hA hB h (Data.index hR i))
    (fun i j => descentHomLocalFamily_compatible F J R Q A B hA hB hR h (Data.index hR i) j)

/-- Extend a compatible arrow from any original covering sieve. -/
def descendHom (R : Sieve X) (hR : R ∈ J X) (A B : Presentation F J X)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B) : A ⟶ B :=
  Presentation.liftHom A B
    (J.intersection_covering (J.intersection_covering A.covering B.covering) hR)
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
    (descentHomDatum F J R ((A.sieve ⊓ B.sieve) ⊓ R) A B
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right h)

/-- Every supplied local arrow is recovered by extension. -/
theorem descendHom_map (R : Sieve X) (hR : R ∈ J X) (A B : Presentation F J X)
    (h : ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj A ⟶
        ((presentationPseudofunctor F J).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj B) :
    ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).map (descendHom F J R hR A B h) = h := by
  let Q := (A.sieve ⊓ B.sieve) ⊓ R
  have hA : Q ≤ A.sieve := inf_le_left.trans inf_le_left
  have hB : Q ≤ B.sieve := inf_le_left.trans inf_le_right
  have hQ : Q ∈ J X := J.intersection_covering
    (J.intersection_covering A.covering B.covering) hR
  ext i
  apply Presentation.observe_injective (J.pullback_stable i.obj.hom hQ)
    (Sieve.pullback_monotone i.obj.hom hA) (Sieve.pullback_monotone i.obj.hom hB)
  ext j
  have he := congrArg (fun f => f.hom (Data.pullIndex i.obj.hom j))
    (Presentation.observe_liftHom A B hQ hA hB
      (descentHomDatum F J R Q A B hA hB inf_le_right h))
  exact he.trans (descentHomLocalFamily_compatible F J R Q A B hA hB inf_le_right h i j).symm

/-- Full arrow descent on an arbitrary original covering sieve. -/
def toDescentDataFullyFaithful (R : Sieve X) (hR : R ∈ J X) :
    ((presentationPseudofunctor F J).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).FullyFaithful where
  preimage {A B} h := descendHom F J R hR A B h
  map_preimage h := descendHom_map F J R hR _ _ h
  preimage_map _f := (toDescentDataFaithful F J R hR).map_injective
    (descendHom_map F J R hR _ _ _)

/-- The constructed fibers satisfy morphism descent for every original cover. -/
instance presentationIsPrestack : (presentationPseudofunctor F J).IsPrestack J :=
  Pseudofunctor.IsPrestack.of_isPrestackFor (fun _ R hR =>
    ⟨⟨toDescentDataFullyFaithful F J R hR⟩⟩)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical output descent transitions are the equality of the two composite restrictions. -/
theorem canonicalTransition_eq {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ X)
    (A : Presentation F J X) {Y : C} (q : Y ⟶ X) {i₁ i₂ : ι}
    (k₁ : Y ⟶ U i₁) (k₂ : Y ⟶ U i₂) (h₁ : k₁ ≫ f i₁ = q) (h₂ : k₂ ≫ f i₂ = q) :
    (((presentationPseudofunctor F J).toDescentData f).obj A).hom q k₁ k₂ h₁ h₂ =
      @eqToHom (Presentation F J Y) _ _ _ (by
        change Presentation.pullObj (Presentation.pullObj A (f i₁)) k₁ =
          Presentation.pullObj (Presentation.pullObj A (f i₂)) k₂
        rw [Presentation.pullObj_comp, Presentation.pullObj_comp, h₁, h₂]) := by
  simp [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
    Pseudofunctor.mapComp', PrelaxFunctor.map₂_eqToHom,
    presentationPseudofunctor, presentationFunctor, Functor.toPseudofunctor']

/-- The unit restriction comparison is obtained from native canonical descent. -/
def unitComparisonObj {Y : C} (k : Y ⟶ X) (a : F.obj (.mk (op X))) :
    (Presentation.restriction k).obj (unitObj F J a) ≅
      unitObj F J ((F.map k.op.toLoc).toFunctor.obj a) :=
  Presentation.isoOfData _ _ (J.pullback_stable k (J.top_mem X)) (le_refl _) le_top
    ((Data.canonicalPullIso F k (R := ⊤)).app a)

/-- The actual unit commutes with arbitrary restriction, on all arrows. -/
def unitComparison {Y : C} (k : Y ⟶ X) :
    unitFunctor F J ⋙ Presentation.restriction k ≅
      (F.map k.op.toLoc).toFunctor ⋙ unitFunctor F J :=
  NatIso.ofComponents (unitComparisonObj F J k) (fun {a b} f => by
    apply Presentation.observe_injective (J.pullback_stable k (J.top_mem X))
      (le_refl _) le_top
    dsimp only [Functor.comp_obj, Functor.comp_map, unitFunctor, Presentation.restriction]
    rw [Presentation.observe_comp (Presentation.pullObj (unitObj F J a) k)
      (Presentation.pullObj (unitObj F J b) k) (unitObj F J ((F.map k.op.toLoc).toFunctor.obj b))
      _ _ (le_refl _) (le_refl _) le_top,
      Presentation.observe_comp (Presentation.pullObj (unitObj F J a) k)
      (unitObj F J ((F.map k.op.toLoc).toFunctor.obj a))
      (unitObj F J ((F.map k.op.toLoc).toFunctor.obj b)) _ _ (le_refl _) le_top le_top]
    dsimp only [unitComparisonObj, Presentation.isoOfData, Presentation.restriction]
    rw [Presentation.observe_liftHom, Presentation.observe_liftHom]
    exact (Data.canonicalPullIso F k (R := ⊤)).hom.naturality f)

/-- The forward strong-unit comparison retains the input compositor. -/
theorem unitComparison_hom_component {Y : C} (k : Y ⟶ X) (a : F.obj (.mk (op X)))
    {Q : Sieve Y} (hQ : Q ≤ (⊤ : Sieve X).pullback k) (i : Q.arrows.category) :
    (Presentation.observe (unitComparisonObj F J k a).hom hQ le_top).hom i =
      (F.mapComp' k.op.toLoc i.obj.hom.op.toLoc (i.obj.hom ≫ k).op.toLoc
        (by simp)).hom.toNatTrans.app a := by
  have e := Presentation.observe_liftHom_refine
    (Presentation.pullObj (unitObj F J a) k)
    (unitObj F J ((F.map k.op.toLoc).toFunctor.obj a))
    (J.pullback_stable k (J.top_mem X)) (le_refl _) le_top hQ
    ((Data.canonicalPullIso F k (R := ⊤)).hom.app a)
  have ei := congrArg (fun φ => φ.hom i) e
  dsimp only [Data.restrict] at ei
  exact ei.trans (Data.canonicalPullIso_hom F k a (Data.index hQ i))

/-- On every original arrow, the strong-unit comparison retains the inverse compositor. -/
theorem unitComparison_inv_component {Y : C} (k : Y ⟶ X) (a : F.obj (.mk (op X)))
    {Q : Sieve Y} (hQ : Q ≤ (⊤ : Sieve X).pullback k) (i : Q.arrows.category) :
    (Presentation.observe (unitComparisonObj F J k a).inv le_top hQ).hom i =
      (F.mapComp' k.op.toLoc i.obj.hom.op.toLoc (i.obj.hom ≫ k).op.toLoc
        (by simp)).inv.toNatTrans.app a := by
  have e := Presentation.observe_liftHom_refine
    (unitObj F J ((F.map k.op.toLoc).toFunctor.obj a))
    (Presentation.pullObj (unitObj F J a) k)
    (J.pullback_stable k (J.top_mem X)) le_top (le_refl _) hQ
    ((Data.canonicalPullIso F k (R := ⊤)).inv.app a)
  have ei := congrArg (fun φ => φ.hom i) e
  dsimp only [Data.restrict] at ei
  exact ei.trans (Data.canonicalPullIso_inv F k a (Data.index hQ i))

/-- The unit comparison respects identity substitution. -/
theorem unitComparison_id (a : F.obj (.mk (op X))) :
    (unitComparisonObj F J (𝟙 X) a).inv ≫
      eqToHom (Presentation.pullObj_id (unitObj F J a)) =
        unitMap F J ((F.mapId (.mk (op X))).hom.toNatTrans.app a) := by
  apply Presentation.observe_injective (J.top_mem X) (le_refl _) (le_refl _)
  dsimp only
  erw [Presentation.observe_comp
    (unitObj F J ((F.map (𝟙 X).op.toLoc).toFunctor.obj a))
    (Presentation.pullObj (unitObj F J a) (𝟙 X)) (unitObj F J a) _ _
    (le_refl _) (by simp) (le_refl _), Presentation.observe_eqToHom]
  ext i
  dsimp only [Pseudofunctor.DescentData.comp_hom]
  erw [unitComparison_inv_component]
  erw [Data.eqToHom_hom]
  simp only [Presentation.observe, unitMap, Data.restrict, Data.pull, Data.pullIndex]
  erw [F.mapComp'_eq_mapComp, F.mapComp_id_left_inv]
  simp [Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  exact (CategoryTheory.Functor.congr_hom
    (congrArg (fun f => (F.map f).toFunctor) (Strict.id_comp i.obj.hom.op.toLoc).symm)
    ((F.mapId (.mk (op X))).hom.toNatTrans.app a)).symm

/-- A restricted comparison still records the actual input compositor. -/
theorem unitComparison_pull_inv_component {Y Z : C} (k : Y ⟶ X) (l : Z ⟶ Y)
    (a : F.obj (.mk (op X))) {Q : Sieve Z}
    (hQ : Q ≤ ((⊤ : Sieve X).pullback k).pullback l) (i : Q.arrows.category) :
    (Presentation.observe ((Presentation.restriction l).map (unitComparisonObj F J k a).inv)
      (by simp [Presentation.restriction]) hQ).hom i =
      (F.mapComp' k.op.toLoc (i.obj.hom ≫ l).op.toLoc ((i.obj.hom ≫ l) ≫ k).op.toLoc
        (by simp)).inv.toNatTrans.app a :=
  unitComparison_inv_component F J k a (le_refl _) (Data.pullIndex l (Data.index hQ i))

private theorem compositor_inv_transport {A B D : LocallyDiscrete Cᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ D) (t t' : A ⟶ D) (ht : f ≫ g = t) (ht' : f ≫ g = t')
    (e : t = t') (a : F.obj A) :
    (F.mapComp' f g t ht).inv.toNatTrans.app a ≫
      eqToHom (congrArg (fun t => (F.map t).toFunctor.obj a) e) =
        (F.mapComp' f g t' ht').inv.toNatTrans.app a := by
  cases e
  simp

/-- The unit comparisons retain composition coherence of the input. -/
theorem unitComparison_comp {Y Z : C} (k : Y ⟶ X) (l : Z ⟶ Y) (a : F.obj (.mk (op X))) :
    (unitComparisonObj F J (l ≫ k) a).inv ≫
      eqToHom (Presentation.pullObj_comp (unitObj F J a) k l).symm =
    unitMap F J ((F.mapComp k.op.toLoc l.op.toLoc).hom.toNatTrans.app a) ≫
      (unitComparisonObj F J l ((F.map k.op.toLoc).toFunctor.obj a)).inv ≫
      (Presentation.restriction l).map (unitComparisonObj F J k a).inv := by
  let A := unitObj F J ((F.map (l ≫ k).op.toLoc).toFunctor.obj a)
  let B := unitObj F J ((F.map l.op.toLoc).toFunctor.obj ((F.map k.op.toLoc).toFunctor.obj a))
  let D := Presentation.pullObj (unitObj F J ((F.map k.op.toLoc).toFunctor.obj a)) l
  let E := Presentation.pullObj (Presentation.pullObj (unitObj F J a) k) l
  let H := Presentation.pullObj (unitObj F J a) (l ≫ k)
  have hA : (⊤ : Sieve Z) ≤ A.sieve := le_refl _
  have hB : (⊤ : Sieve Z) ≤ B.sieve := le_refl _
  have hD : (⊤ : Sieve Z) ≤ D.sieve := by simp [D]
  have hE : (⊤ : Sieve Z) ≤ E.sieve := by simp [E]
  have hH : (⊤ : Sieve Z) ≤ H.sieve := by simp [H]
  apply Presentation.observe_injective (J.top_mem Z) hA hE
  dsimp only
  erw [Presentation.observe_comp A H E _ _ hA hH hE,
    Presentation.observe_comp A B E _ _ hA hB hE,
    Presentation.observe_comp B D E _ _ hB hD hE,
    Presentation.observe_eqToHom]
  ext i
  dsimp only [Pseudofunctor.DescentData.comp_hom]
  erw [unitComparison_inv_component, unitComparison_inv_component,
    unitComparison_pull_inv_component, Data.eqToHom_hom]
  dsimp only [Presentation.observe, unitMap, Data.restrict]
  erw [compositor_inv_transport F (l ≫ k).op.toLoc i.obj.hom.op.toLoc
    (i.obj.hom ≫ l ≫ k).op.toLoc ((i.obj.hom ≫ l) ≫ k).op.toLoc
    (by cat_disch) (by cat_disch) (by simp [Category.assoc]) a]
  dsimp only [A, E, unitObj, Presentation.pullObj, Data.pull, Data.restrict,
    Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
  simpa [Pseudofunctor.mapComp'_eq_mapComp] using!
    F.mapComp'₀₂₃_inv_app k.op.toLoc l.op.toLoc i.obj.hom.op.toLoc
      (l ≫ k).op.toLoc (i.obj.hom ≫ l).op.toLoc ((i.obj.hom ≫ l) ≫ k).op.toLoc
      rfl rfl (by cat_disch) a

section Unit
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [P.IsPrestack J]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual strong unit in a common universe containing the site and fibers. -/
def unit : P ⟶ presentationPseudofunctor P J where
  app X := (unitFunctor P J (X := X.as.unop)).toCatHom
  naturality k := Cat.Hom.isoMk (unitComparison P J k.as.unop).symm
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    ext a
    simp
  naturality_id X := by
    ext a
    simpa [unitComparison, presentationPseudofunctor, presentationFunctor,
      CategoryTheory.Functor.toPseudofunctor', Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      Cat.eqToHom_app] using! unitComparison_id P J a
  naturality_comp f g := by
    ext a
    simpa [unitComparison, presentationPseudofunctor, presentationFunctor,
      CategoryTheory.Functor.toPseudofunctor', Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.eqToHom_app] using! unitComparison_comp P J f.as.unop g.as.unop a

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On every local arrow, the unit sends a transition to its native pullback. -/
theorem unit_mapHom_component {X₁ X₂ Y : C}
    (a : P.obj (.mk (op X₁))) (b : P.obj (.mk (op X₂)))
    (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
    (h : (P.map f₁.op.toLoc).toFunctor.obj a ⟶ (P.map f₂.op.toLoc).toFunctor.obj b)
    {Q : Sieve Y} (i : Q.arrows.category) :
    (Presentation.observe (StackDescentTransformation.mapHom (unit.{u,v,r,w} J P) f₁ f₂ h)
      (by change Q ≤ (⊤ : Sieve X₁).pullback f₁; simp)
      (by change Q ≤ (⊤ : Sieve X₂).pullback f₂; simp)).hom i =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom h i.obj.hom
        (i.obj.hom ≫ f₁) (i.obj.hom ≫ f₂) rfl rfl := by
  let A := Presentation.pullObj (unitObj P J a) f₁
  let B := unitObj P J ((P.map f₁.op.toLoc).toFunctor.obj a)
  let D := unitObj P J ((P.map f₂.op.toLoc).toFunctor.obj b)
  let E := Presentation.pullObj (unitObj P J b) f₂
  change (Presentation.observe
    (@CategoryStruct.comp (Presentation P J Y) _ A B E
      (unitComparisonObj P J f₁ a).hom
      (@CategoryStruct.comp (Presentation P J Y) _ B D E
        (unitMap P J h) (unitComparisonObj P J f₂ b).inv))
    (show Q ≤ A.sieve by simp [A]) (show Q ≤ E.sieve by simp [E])).hom i = _
  erw [Presentation.observe_comp A B E _ _ (by simp [A]) le_top (by simp [E]),
    Presentation.observe_comp B D E _ _ le_top le_top (by simp [E])]
  dsimp only [Pseudofunctor.DescentData.comp_hom]
  erw [unitComparison_hom_component, unitComparison_inv_component]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A native input descent presentation is effective after applying the actual unit. -/
def presentationDescentIso (A : Presentation P J X) :
    (StackDescentTransformation.map (unit.{u,v,r,w} J P)
      (fun i : A.sieve.arrows.category => i.obj.hom)).obj A.datum ≅
    ((presentationPseudofunctor P J).toDescentData
      (fun i : A.sieve.arrows.category => i.obj.hom)).obj A :=
  Pseudofunctor.DescentData.isoMk (fun i => localUnitIso P J A i) (by
    intro Y q i₁ i₂ k₁ k₂ h₁ h₂
    let Q := A.sieve.pullback q
    have hB : Q ≤ (A.sieve.pullback i₁.obj.hom).pullback k₁ := by
      intro Z t ht
      change A.sieve ((t ≫ k₁) ≫ i₁.obj.hom)
      change A.sieve (t ≫ q) at ht
      simpa only [Category.assoc, h₁] using ht
    have hE : Q ≤ (A.sieve.pullback i₂.obj.hom).pullback k₂ := by
      intro Z t ht
      change A.sieve ((t ≫ k₂) ≫ i₂.obj.hom)
      change A.sieve (t ≫ q) at ht
      simpa only [Category.assoc, h₂] using ht
    let S := Presentation.pullObj (unitObj P J (A.datum.obj i₁)) k₁
    let B := Presentation.pullObj (Presentation.pullObj A i₁.obj.hom) k₁
    let D := Presentation.pullObj (unitObj P J (A.datum.obj i₂)) k₂
    let E := Presentation.pullObj (Presentation.pullObj A i₂.obj.hom) k₂
    apply Presentation.observe_injective (J.pullback_stable q A.covering)
      (show Q ≤ S.sieve by simp [S]) hE
    dsimp only
    erw [Presentation.observe_comp S B E _ _ (by simp [S]) hB hE,
      Presentation.observe_comp S D E _ _ (by simp [S]) (by simp [D]) hE]
    ext j
    dsimp only [Pseudofunctor.DescentData.comp_hom]
    erw [localUnitIso_pull_hom_component, localUnitIso_pull_hom_component,
      canonicalTransition_eq, Presentation.observe_eqToHom, Data.eqToHom_hom]
    change _ =
      (Presentation.observe
        (StackDescentTransformation.mapHom (unit.{u,v,r,w} J P) k₁ k₂
          (A.datum.hom q k₁ k₂ h₁ h₂)) _ _).hom j ≫ _
    erw [unit_mapHom_component, Data.localIso_hom, Data.localIso_hom]
    rw [A.datum.pullHom_hom j.obj.hom q ((j.obj.hom ≫ k₂) ≫ i₂.obj.hom)
      (by simp [Category.assoc, h₂]) k₁ k₂ h₁ h₂
      (j.obj.hom ≫ k₁) (j.obj.hom ≫ k₂) rfl rfl]
    dsimp only [Data.pullIndex, Data.index]
    erw [A.datum.hom_comp_assoc]
    apply eq_of_heq
    apply (comp_eqToHom_heq _ _).trans
    congr! 2
    · congr! 1
      apply ObjectProperty.FullSubcategory.ext
      dsimp
      rw [Category.assoc, h₁, Category.assoc, h₂]
    · change A.datum.obj (Data.pullIndex i₁.obj.hom (Data.pullIndex k₁ (Data.index hB j))) =
        A.datum.obj (Data.pullIndex i₂.obj.hom (Data.pullIndex k₂ (Data.index hE j)))
      congr! 1
      apply ObjectProperty.FullSubcategory.ext
      dsimp
      rw [Category.assoc, h₁, Category.assoc, h₂]
    · change (j.obj.hom ≫ k₁) ≫ i₁.obj.hom = (j.obj.hom ≫ k₂) ≫ i₂.obj.hom
      rw [Category.assoc, h₁, Category.assoc, h₂]
    · apply ObjectProperty.FullSubcategory.ext
      dsimp
      rw [Category.assoc, h₁, Category.assoc, h₂])

end Unit

section ObjectDescent
variable {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ X)
variable (D : (presentationPseudofunctor F J).DescentData f)

/-- Flatten all original covering sieves chosen by the local presentations. -/
abbrev FlattenedIndex := Σ i, (D.obj i).sieve.arrows.category

abbrev flattenedArrow (i : FlattenedIndex F J f D) : i.2.obj.left ⟶ X :=
  i.2.obj.hom ≫ f i.1

/-- Flattening retains a genuine original-site cover, including empty families. -/
theorem flattened_covering (hf : Sieve.ofArrows U f ∈ J X) :
    Sieve.ofArrows (fun i : FlattenedIndex F J f D => i.2.obj.left)
      (flattenedArrow F J f D) ∈ J X := by
  have h := J.bindOfArrows hf (fun i =>
    (show Sieve.generate (Presieve.ofArrows
      (fun j : (D.obj i).sieve.arrows.category => j.obj.left) (fun j => j.obj.hom)) ∈ J (U i) by
        simpa only [Sieve.ofArrows, Sieve.ofArrows_category] using (D.obj i).covering))
  rwa [Presieve.bindOfArrows_ofArrows] at h

/-- Restriction of descent to the family of all chosen local presentations. -/
def flattenedFunctor : (presentationPseudofunctor F J).DescentData f ⥤
    (presentationPseudofunctor F J).DescentData (flattenedArrow F J f D) :=
  Pseudofunctor.DescentData.pullFunctor (presentationPseudofunctor F J)
    (p := 𝟙 X) (α := Sigma.fst) (p' := fun i => i.2.obj.hom)
    (fun _ => by simp [flattenedArrow])

/-- Pull the output datum to the flattened family. -/
def flattenedData : (presentationPseudofunctor F J).DescentData (flattenedArrow F J f D) :=
  (flattenedFunctor F J f D).obj D

/-- Flattening a covering datum retains and reflects every arrow. -/
def flattenedFullyFaithful (hf : Sieve.ofArrows U f ∈ J X) :
    (flattenedFunctor F J f D).FullyFaithful :=
  Pseudofunctor.DescentData.fullyFaithfulPullFunctor (presentationPseudofunctor F J) (J := J)
    (f := f) (f' := flattenedArrow F J f D)
    (α := Sigma.fst) (p' := fun i => i.2.obj.hom) (fun _ => rfl)
    (flattened_covering F J f D hf)

/-- Canonical descent remains canonical after flattening. -/
def flattenedCanonicalIso :
    (presentationPseudofunctor F J).toDescentData f ⋙ flattenedFunctor F J f D ≅
      (presentationPseudofunctor F J).toDescentData (flattenedArrow F J f D) :=
  Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso (presentationPseudofunctor F J)
    (p := 𝟙 X) (f := f) (f' := flattenedArrow F J f D)
    (α := Sigma.fst) (p' := fun i => i.2.obj.hom)
    (fun _ => by simp [flattenedArrow]) ≪≫
  Functor.isoWhiskerRight (Cat.Hom.toNatIso ((presentationPseudofunctor F J).mapId (.mk (op X)))) _ ≪≫
    Functor.leftUnitor _

/-- Choose a factorization of an arrow in the sieve generated by a family. -/
def familyFactor (p : (Sieve.ofArrows U f).arrows.category) :
    Σ i, { k : p.obj.left ⟶ U i // k ≫ f i = p.obj.hom } :=
  Classical.choice (by
    obtain ⟨_, k, _, ⟨i⟩, hk⟩ := p.property
    exact ⟨⟨i, ⟨k, hk⟩⟩⟩)

/-- Extend a family's datum to the arrows of its generated sieve. -/
def familyExtensionFunctor : F.DescentData f ⥤ Data F (Sieve.ofArrows U f) :=
  Pseudofunctor.DescentData.pullFunctor F (p := 𝟙 X)
    (α := fun p => (familyFactor f p).1) (p' := fun p => (familyFactor f p).2.val)
    (fun p => by simpa using (familyFactor f p).2.property)

/-- Generated-sieve extension retains and reflects every compatible arrow. -/
def familyExtensionFullyFaithful (hf : Sieve.ofArrows U f ∈ J X) :
    (familyExtensionFunctor F f).FullyFaithful :=
  Pseudofunctor.DescentData.fullyFaithfulPullFunctor F (J := J)
    (f := f) (f' := fun p : (Sieve.ofArrows U f).arrows.category => p.obj.hom)
    (α := fun p => (familyFactor f p).1) (p' := fun p => (familyFactor f p).2.val)
    (fun p => (familyFactor f p).2.property)
    (by simpa only [Sieve.ofArrows_category] using hf)

/-- Extension of canonical descent is canonical descent on the generated sieve. -/
def familyExtensionCanonicalIso :
    F.toDescentData f ⋙ familyExtensionFunctor F f ≅
      F.toDescentData (fun p : (Sieve.ofArrows U f).arrows.category => p.obj.hom) :=
  Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F
    (p := 𝟙 X) (f := f)
    (f' := fun p : (Sieve.ofArrows U f).arrows.category => p.obj.hom)
    (α := fun p => (familyFactor f p).1) (p' := fun p => (familyFactor f p).2.val)
    (fun p => by simpa using (familyFactor f p).2.property) ≪≫
  Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId (.mk (op X)))) _ ≪≫
    Functor.leftUnitor _

/-- Every original covering-family datum defines an object of the completion. -/
def familyPresentation (hf : Sieve.ofArrows U f ∈ J X) (E : F.DescentData f) : Presentation F J X :=
  ⟨Sieve.ofArrows U f, hf, (familyExtensionFunctor F f).obj E⟩

end ObjectDescent

section LiftObjects
variable (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [P.IsPrestack J]
variable {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ X)
variable (D : (presentationPseudofunctor P J).DescentData f)

/-- Full faithfulness of the actual unit lifts the flattened cocycle into the input. -/
def flattenedInputData : P.DescentData (flattenedArrow P J f D) :=
  StackDescentTransformation.liftData (unit.{u,v,r,w} J P) (fun _ => unitFullyFaithful P J)
    (flattenedData P J f D) (fun i => (D.obj i.1).datum.obj i.2)
    (fun i => localUnitIso P J (D.obj i.1) i.2)

/-- The lifted input cocycle recovers the entire flattened output datum. -/
def flattenedInputDataIso :
    (StackDescentTransformation.map (unit.{u,v,r,w} J P) (flattenedArrow P J f D)).obj
      (flattenedInputData.{u,v,r,w,_} J P f D) ≅ flattenedData P J f D :=
  StackDescentTransformation.liftDataIso (unit.{u,v,r,w} J P) (fun _ => unitFullyFaithful P J)
    (flattenedData P J f D) (fun i => (D.obj i.1).datum.obj i.2)
    (fun i => localUnitIso P J (D.obj i.1) i.2)

/-- Every covering-family input cocycle becomes effective under the unit. -/
def familyUnitEffectiveness (hf : Sieve.ofArrows U f ∈ J X) (E : P.DescentData f) :
    ((presentationPseudofunctor P J).toDescentData f).obj (familyPresentation P J f hf E) ≅
      (StackDescentTransformation.map (unit.{u,v,r,w} J P) f).obj E :=
  (familyExtensionFullyFaithful (presentationPseudofunctor P J) J f hf).preimageIso
    ((familyExtensionCanonicalIso (presentationPseudofunctor P J) f).app
        (familyPresentation P J f hf E) ≪≫
      (presentationDescentIso.{u,v,r,w} J P (familyPresentation P J f hf E)).symm ≪≫
      (StackDescentTransformation.pullIso (unit.{u,v,r,w} J P) f
        (p := 𝟙 X) (f' := fun p : (Sieve.ofArrows U f).arrows.category => p.obj.hom)
        (α := fun p => (familyFactor f p).1) (p' := fun p => (familyFactor f p).2.val)
        (fun p => by simpa using (familyFactor f p).2.property)).app E)

/-- The object glued from arbitrary presentation-valued descent. -/
def completionObj (hf : Sieve.ofArrows U f ∈ J X) : Presentation P J X :=
  familyPresentation P J (flattenedArrow P J f D) (flattened_covering P J f D hf)
    (flattenedInputData.{u,v,r,w,_} J P f D)

/-- The glued object recovers the complete original descent datum. -/
def completionIso (hf : Sieve.ofArrows U f ∈ J X) :
    ((presentationPseudofunctor P J).toDescentData f).obj
      (completionObj.{u,v,r,w,_} J P f D hf) ≅ D :=
  (flattenedFullyFaithful P J f D hf).preimageIso
    ((flattenedCanonicalIso P J f D).app (completionObj.{u,v,r,w,_} J P f D hf) ≪≫
      familyUnitEffectiveness.{u,v,r,w,_} J P (flattenedArrow P J f D)
        (flattened_covering P J f D hf) (flattenedInputData.{u,v,r,w,_} J P f D) ≪≫
      flattenedInputDataIso.{u,v,r,w,_} J P f D)

end LiftObjects

/-- The completion satisfies ordinary descent for every original covering family. -/
instance presentationIsStack
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [P.IsPrestack J] :
    (presentationPseudofunctor P J).IsStack J where
  toIsPrestack := inferInstance
  essSurj_of_sieve R hR :=
    { mem_essImage D :=
        ⟨completionObj.{u,v,r,w,_} J P (fun i : R.arrows.category => i.obj.hom) D
          (by simpa only [Sieve.ofArrows_category] using hR),
          ⟨completionIso.{u,v,r,w,_} J P (fun i : R.arrows.category => i.obj.hom) D
            (by simpa only [Sieve.ofArrows_category] using hR)⟩⟩ }

/-- The actual canonical descent functor is an equivalence for an arbitrary original cover. -/
def completionEquivalence
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [P.IsPrestack J]
    {ι : Type*} {U : ι → C} (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X) :
    (presentationPseudofunctor P J).obj (.mk (op X)) ≌
      (presentationPseudofunctor P J).DescentData f := by
  letI := presentationIsStack.{u,v,r,w} J P
  letI := (presentationPseudofunctor P J).isEquivalence_toDescentData f hf
  exact ((presentationPseudofunctor P J).toDescentData f).asEquivalence

end SquareKit.OriginalSiteStackification
