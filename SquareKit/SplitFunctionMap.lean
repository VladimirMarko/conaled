import SquareKit.SplitFunctionTerms

/-! Natural maps of dependent outputs act on all-restriction functions. -/
namespace SquareKit.SplitPresheaf
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w}

def mapTerm {A B : Ty F} (f : A ⟶ B) (t : Tm A) : Tm B where
  val c := f.app c (t.val c)
  natural {c d} g := (NatTrans.naturality_apply f g (t.val c)).symm.trans
    (congrArg (f.app d) (t.natural g))

@[simp] theorem mapTerm_id (A : Ty F) (t : Tm A) : mapTerm (𝟙 A) t = t := rfl
@[simp] theorem mapTerm_comp {A B D : Ty F} (f : A ⟶ B) (g : B ⟶ D)
    (t : Tm A) : mapTerm g (mapTerm f t) = mapTerm (f ≫ g) t := rfl

def isoTerms {A B : Ty F} (e : A ≅ B) : Tm A ≃ Tm B where
  toFun := mapTerm e.hom
  invFun := mapTerm e.inv
  left_inv t := by rw [mapTerm_comp, e.hom_inv_id, mapTerm_id]
  right_inv t := by rw [mapTerm_comp, e.inv_hom_id, mapTerm_id]
end SquareKit.SplitPresheaf

set_option backward.isDefEq.respectTransparency false
namespace SquareKit.SplitFunctionDiagram
open CategoryTheory
universe u v w u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {F : C ⥤ Type w}
def mapBody (A : SplitPresheaf.Ty F) {B B' : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (k : B ⟶ B') (K : D ⥤ F.Elements) (t : Sections (diagram A B K)) : Sections (diagram A B' K) where
  val x := k.app ((totalDiagram A K).obj x) (t.val x)
  natural {x y} f := (NatTrans.naturality_apply k ((totalDiagram A K).map f) (t.val x)).symm.trans
    (congrArg (k.app ((totalDiagram A K).obj y)) (t.natural f))

theorem mapBody_heq (A : SplitPresheaf.Ty F) {B B' : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (k : B ⟶ B') {K L : D ⥤ F.Elements} (h : K = L)
    {t : Sections (diagram A B K)} {s : Sections (diagram A B L)} (ht : HEq t s) :
    HEq (mapBody A k K t) (mapBody A k L s) := by cases h; cases ht; rfl

def piMap (A : SplitPresheaf.Ty F) {B B' : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (k : B ⟶ B') : pi A B ⟶ pi A B' where
  app x := ↾(mapBody A k (restrictions F x))
  naturality {x y} f := by
    apply ConcreteCategory.hom_ext
    intro t
    change mapBody A k (restrictions F y) (restrict A B f t) =
      restrict A B' f (mapBody A k (restrictions F x) t)
    apply eq_of_heq
    exact (mapBody_heq A k (restrictions_map f).symm (restrict_heq A B f t)).trans
      (restrict_heq A B' f (mapBody A k (restrictions F x) t)).symm

@[simp] theorem piMap_id (A : SplitPresheaf.Ty F) (B : SplitPresheaf.Ty (SplitPresheaf.extension A)) :
    piMap A (𝟙 B) = 𝟙 (pi A B) := rfl
@[simp] theorem piMap_comp (A : SplitPresheaf.Ty F) {B B' B'' : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (f : B ⟶ B') (g : B' ⟶ B'') : piMap A (f ≫ g) = piMap A f ≫ piMap A g := rfl

def piIso (A : SplitPresheaf.Ty F) {B B' : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (e : B ≅ B') : pi A B ≅ pi A B' where
  hom := piMap A e.hom
  inv := piMap A e.inv
  hom_inv_id := by rw [← piMap_comp, e.hom_inv_id, piMap_id]
  inv_hom_id := by rw [← piMap_comp, e.inv_hom_id, piMap_id]
variable {F : C ⥤ Type (max u v)}

theorem mapTerm_lam (A : SplitPresheaf.Ty F) {B D : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (f : B ⟶ D) (t : SplitPresheaf.Tm B) :
    SplitPresheaf.mapTerm (piMap A f) (lam A t) = lam A (SplitPresheaf.mapTerm f t) := rfl

theorem mapTerm_unlam (A : SplitPresheaf.Ty F) {B D : SplitPresheaf.Ty (SplitPresheaf.extension A)}
    (f : B ⟶ D) (t : SplitPresheaf.Tm (pi A B)) :
    unlam A (SplitPresheaf.mapTerm (piMap A f) t) = SplitPresheaf.mapTerm f (unlam A t) := by
  apply (terms A D).injective
  change lam A (unlam A _) = lam A _
  rw [eta, ← mapTerm_lam, eta]
end SquareKit.SplitFunctionDiagram
