import SquareKit.DiscreteSheaf

/-! Unpack successive probes at an arbitrary test object. The factor
applied first to the target is the first coordinate of the product. -/
noncomputable section
namespace SquareKit.ProbeComposition
open CategoryTheory SheafRelation SheafFunction
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B D F X Y : Sheaf J (Type (max u v))}

def nest (A B X : Sheaf J (Type (max u v))) : product (product A B) X ≅ product A (product B X) where
  hom := lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _))
  inv := lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  hom_inv_id := rfl
  inv_hom_id := rfl

def pair (A B F X : Sheaf J (Type (max u v))) :
    (X ⟶ exponential B (exponential A F)) ≃ (X ⟶ exponential (product A B) F) where
  toFun h := curry ((nest A B X).hom ≫ uncurry (uncurry h))
  invFun h := curry (curry ((nest A B X).inv ≫ uncurry h))
  left_inv h := by simp
  right_inv h := by simp

theorem parameter (h : X ⟶ exponential B (exponential A F)) (f : Y ⟶ X) :
    pair A B F Y (f ≫ h) = f ≫ pair A B F X h := by
  simp only [pair, Equiv.coe_fn_mk, DiscreteSheaf.uncurry_parameter, ← curry_parameter]
  rfl

def change {P Q : Sheaf J (Type (max u v))} (f : P ⟶ Q) (X : Sheaf J (Type (max u v))) : product P X ⟶ product Q X :=
  lift (fst _ _ ≫ f) (snd _ _)

theorem natural {P Q G : Sheaf J (Type (max u v))} (a : P ⟶ A) (b : Q ⟶ B) (g : F ⟶ G)
    (h : X ⟶ exponential B (exponential A F)) :
    pair P Q G X (curry (curry (change a _ ≫ parameterMap A (change b X) ≫
      uncurry (uncurry h) ≫ g))) =
      curry (change (lift (fst _ _ ≫ a) (snd _ _ ≫ b)) X ≫
        uncurry (pair A B F X h) ≫ g) := by
  simp only [pair, Equiv.coe_fn_mk, beta]
  rfl

theorem associative (h : X ⟶ exponential D (exponential B (exponential A F))) :
    pair (product A B) D F X (curry (pair A B F _ (uncurry h))) =
      curry (change (nest A B D).hom X ≫
        uncurry (pair A (product B D) F X (pair B D (exponential A F) X h))) := by
  simp only [pair, Equiv.coe_fn_mk, beta, DiscreteSheaf.uncurry_parameter]
  rfl

open CategoryTheory.Limits
variable {U : Sheaf J (Type (max u v))}

def unit (e : IsTerminal U) (F X : Sheaf J (Type (max u v))) :
    (X ⟶ exponential U F) ≃ (X ⟶ F) where
  toFun h := lift (e.from X) (𝟙 X) ≫ uncurry h
  invFun h := curry (snd _ _ ≫ h)
  left_inv h := by
    have p : snd U X ≫ lift (e.from X) (𝟙 X) = 𝟙 _ := by
      have k : snd U X ≫ e.from X = fst _ _ := e.hom_ext _ _
      change lift (snd U X ≫ e.from X) (snd U X) = _
      rw [k]
      rfl
    dsimp only
    rw [← Category.assoc,p,Category.id_comp,eta]
  right_inv h := by dsimp only; rw [beta]; rfl

theorem unit_left (e : IsTerminal U) (h : X ⟶ exponential A (exponential U F)) :
    curry (unit e F _ (uncurry h)) =
      curry (change (lift (e.from A) (𝟙 A)) X ≫ uncurry (pair U A F X h)) := by
  simp only [unit,pair,Equiv.coe_fn_mk,beta]
  rw [show e.from (product A X) = fst A X ≫ e.from A from e.hom_ext _ _]
  rfl

theorem unit_right (e : IsTerminal U) (h : X ⟶ exponential U (exponential A F)) :
    unit e _ X h =
      curry (change (lift (𝟙 A) (e.from A)) X ≫ uncurry (pair A U F X h)) := by
  have eq : change (lift (𝟙 A) (e.from A)) X ≫ (nest A U X).hom =
      parameterMap A (lift (e.from X) (𝟙 X)) := by
    have k : fst A X ≫ e.from A = snd A X ≫ e.from X := e.hom_ext _ _
    change lift (fst A X) (lift (fst A X ≫ e.from A) (snd A X)) = _
    rw [k]
    rfl
  simp only [unit,pair,Equiv.coe_fn_mk,beta,← Category.assoc,eq,curry_parameter,eta]

end SquareKit.ProbeComposition
