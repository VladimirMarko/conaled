import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.EqToHom

/-! Extending a specified natural isomorphism along an injection on objects. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Realignment
open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (i : C ⥤ D) (F : D ⥤ E) (G : C ⥤ E)

private theorem extend {α β : Type*} (f : α → β) (h : Function.Injective f) {P : β → Sort*}
    (s : ∀ a, P (f a)) (d : ∀ b, P b) :
    ∃ t : ∀ b, P b, ∀ a, t (f a) = s a := by
  classical
  refine ⟨fun b => if p : ∃ a, f a = b then p.choose_spec ▸ s p.choose else d b, ?_⟩
  intro a
  have p : ∃ x, f x = f a := ⟨a, rfl⟩
  simp only [dite_eq_left p]
  have k : ∀ x (r : f x = f a), (r ▸ s x : P (f a)) = s a := by
    intro x r
    obtain rfl := h r
    rfl
  exact k _ _

theorem realign (hi : Function.Injective i.obj) (e : G ≅ i ⋙ F) :
    ∃ (H : D ⥤ E) (r : H ≅ F) (p : i ⋙ H = G),
      CategoryTheory.Functor.whiskerLeft i r.hom = eqToHom p ≫ e.hom := by
  let P (x : D) := Σ y, F.obj x ≅ y
  obtain ⟨t, h⟩ := extend i.obj hi (P := P)
    (fun x => ⟨G.obj x, (e.app x).symm⟩) (fun x => ⟨_, Iso.refl _⟩)
  let H := F.copyObj (fun x => (t x).1) (fun x => (t x).2)
  let r : H ≅ F := (F.isoCopyObj _ (fun x => (t x).2)).symm
  have a : ∀ x, (i ⋙ H).obj x = G.obj x := fun x => congrArg Sigma.fst (h x)
  have j (x : C) : r.hom.app (i.obj x) = eqToHom (a x) ≫ e.hom.app x := by
    have k : ∀ (z : P (i.obj x)) (b : z = ⟨G.obj x, (e.app x).symm⟩),
        z.2.inv = eqToHom (congrArg Sigma.fst b) ≫ e.hom.app x := by
      intro z b
      subst z
      exact (Category.id_comp _).symm
    exact k _ (h x)
  let m := Functor.isoWhiskerLeft i r ≪≫ e.symm
  have v (x : C) : m.hom.app x = eqToHom (a x) := by
    change r.hom.app (i.obj x) ≫ e.inv.app x = _
    rw [j, Category.assoc, e.hom_inv_id_app, Category.comp_id]
  have p : i ⋙ H = G := CategoryTheory.Functor.ext_of_iso m a v
  refine ⟨H, r, p, ?_⟩
  apply NatTrans.ext
  funext x
  rw [NatTrans.comp_app, eqToHom_app]
  exact j x
end SquareKit.Realignment
