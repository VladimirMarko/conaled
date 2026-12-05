import SquareKit.SheafGroupoidBibundleBicategory

/-! Principal bundles as bibundles from the discrete represented groupoid on their base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Discrete
open CategoryTheory Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Only identity arrows, on an arbitrary sheaf of objects. -/
def operations (X : Sheaf J (Type (max u v))) : Operations J where
  objects := X
  arrows := X
  source := 𝟙 X
  target := 𝟙 X
  unit := 𝟙 X
  inverse := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  unit_source := Category.id_comp _
  unit_target := Category.id_comp _
  inverse_source := Category.id_comp _
  inverse_target := Category.id_comp _
  comp_source := rfl
  comp_target := pullback.condition

variable (X : Sheaf J (Type (max u v)))

instance arrowSubsingleton {Y : Sheaf J (Type (max u v))} (x y : (operations X).Object Y) :
    Subsingleton ((operations X).Arrow x y) where
  allEq f g := by
    apply Operations.Arrow.ext
    have hf : f.map = x.map := by simpa [operations] using f.source
    have hg : g.map = x.map := by simpa [operations] using g.source
    exact hf.trans hg.symm

instance laws : (operations X).Laws where
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- A discrete section arrow forces equality of its objects. -/
theorem section_eq {U : Cᵒᵖ} {x y : (operations X).Section U} (a : x ⟶ y) : x = y := by
  have h := (Operations.sectionArrowEquiv (operations X) x y a).property
  cases x
  cases y
  congr 1
  exact h.1.symm.trans h.2

instance sectionHomSubsingleton {U : Cᵒᵖ} (x y : (operations X).Section U) :
    Subsingleton (x ⟶ y) := arrowSubsingleton X _ _

variable {H : Operations J} [H.Laws]

/-- The discrete left action is forced by equality of the base sections. -/
def leftAction (P : Bundle.Principal H X) : Bundle.LeftAction (H := operations X) P where
  act a _ p := (section_eq X a) ▸ p
  identity _ _ _ := rfl
  comp a b _ _ := by
    obtain rfl := section_eq X a
    obtain rfl := section_eq X b
    rfl
  natural := by
    intro U V f x y a k p
    obtain rfl := section_eq X a
    rfl
  commute := by
    intro U x y a k l g p
    obtain rfl := section_eq X a
    rfl

/-- No additional action data can be chosen over a discrete source. -/
theorem leftAction_unique (P : Bundle.Principal H X) (L : Bundle.LeftAction (H := operations X) P) :
    L = leftAction X P := by
  apply Bundle.LeftAction.ext
  intro U x y a k p
  obtain rfl := section_eq X a
  have ha : a = 𝟙 x := Subsingleton.elim _ _
  subst a
  exact L.identity x k p

/-- An arbitrary principal bundle is a bibundle from its discrete base. -/
def ofPrincipal (P : Bundle.Principal H X) : Bibundle (operations X) H := ⟨P, leftAction X P⟩

/-- All principal-bundle maps extend uniquely to discrete-source bibundle maps. -/
def ofPrincipalMap {P Q : Bundle.Principal H X} (f : Bundle.Map P Q) :
    ofPrincipal X P ⟶ ofPrincipal X Q where
  toMap := f
  left_equivariant a _ _ := by
    obtain rfl := section_eq X a
    rfl

/-- Forget the uniquely determined discrete left action. -/
def forget : Bibundle (operations X) H ⥤ Bundle.Principal H X where
  obj P := P.right
  map f := f.toMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Principal bundles and all their maps give discrete-source bibundles. -/
def fromPrincipal : Bundle.Principal H X ⥤ Bibundle (operations X) H where
  obj := ofPrincipal X
  map := ofPrincipalMap X
  map_id _ := by apply Bibundle.Map.ext; rfl
  map_comp _ _ := by apply Bibundle.Map.ext; rfl

/-- Recovery keeps the underlying principal bundle and all its maps. -/
def recoveryMap (P : Bibundle (operations X) H) : P ⟶ ofPrincipal X P.right where
  toMap := Bundle.Map.ident P.right
  left_equivariant a k p := by
    obtain rfl := section_eq X a
    have ha : a = 𝟙 _ := Subsingleton.elim _ _
    subst a
    exact P.left.identity _ k p

/-- Lift any right-bundle map from a discrete-source bibundle. -/
def liftMap {P : Bibundle (operations X) H} {R : Bundle.Principal H X}
    (f : Bundle.Map P.right R) : P ⟶ ofPrincipal X R :=
  recoveryMap X P ≫ ofPrincipalMap X f

@[simp] theorem liftMap_toMap {P : Bibundle (operations X) H} {R : Bundle.Principal H X}
    (f : Bundle.Map P.right R) : (liftMap X f).toMap = f := rfl

/-- Full mapping-category equivalence, with the original right principal bundle unchanged. -/
def principalEquivalence : Bibundle (operations X) H ≌ Bundle.Principal H X :=
  CategoryTheory.Equivalence.mk (forget X) (fromPrincipal X)
    (NatIso.ofComponents (fun P => asIso (recoveryMap X P)) (by
      intro P Q f
      apply Bibundle.Map.ext
      rfl))
    (NatIso.ofComponents (fun P => Iso.refl P) (by intro P Q f; rfl))

variable {X} {Y Z : Sheaf J (Type (max u v))}

/-- Change the discrete base by the actual principal-bundle pullback. -/
def reindex (r : Y ⟶ X) : Bibundle (operations X) H ⥤ Bibundle (operations Y) H :=
  forget X ⋙ Bundle.restriction r ⋙ fromPrincipal Y

@[simp] theorem reindex_right (r : Y ⟶ X) (P : Bibundle (operations X) H) :
    ((reindex r).obj P).right = Bundle.reindex P.right r := rfl

@[simp] theorem reindex_map_toMap (r : Y ⟶ X) {P Q : Bibundle (operations X) H} (f : P ⟶ Q) :
    ((reindex r).map f).toMap = f.toMap.reindex r := rfl

/-- Forgetting the discrete action commutes with pullback on objects and all maps. -/
theorem reindex_forget (r : Y ⟶ X) :
    reindex (H := H) r ⋙ forget Y = forget X ⋙ Bundle.restriction r := rfl

/-- Reconstructing the discrete action commutes with the same pullback. -/
theorem fromPrincipal_reindex (r : Y ⟶ X) :
    fromPrincipal (H := H) X ⋙ reindex r = Bundle.restriction r ⋙ fromPrincipal Y := rfl

/-- The identity base map recovers the original bibundle. -/
def reindexId : reindex (H := H) (𝟙 X) ≅ 𝟭 (Bibundle (operations X) H) :=
  (principalEquivalence X).unitIso.symm

/-- Successive base changes are the actual composite pullback, on every morphism. -/
def reindexComp (r : Y ⟶ X) (s : Z ⟶ Y) :
    reindex (H := H) r ⋙ reindex s ≅ reindex (s ≫ r) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro P Q f; rfl)

end SquareKit.SheafGroupoid.Discrete
