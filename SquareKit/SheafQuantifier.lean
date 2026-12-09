import SquareKit.SheafPredicate

/-! Universal quantification of closed predicates along arbitrary sheaf maps.
Every further stage and every fiber section is tested. -/
namespace SquareKit.SheafPredicate
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J (Type w)}

def all (P : Subfunctor A.obj) (f : A ⟶ B) : Subfunctor B.obj where
  obj U := {b | ∀ {V : Cᵒᵖ} (g : U ⟶ V) (a : A.obj.obj V),
    f.hom.app V a = B.obj.map g b → P.obj V a}
  map := by
    intro U V g b hb W k a ha
    apply hb (g ≫ k) a
    simpa only [Functor.map_comp, types_comp_apply] using ha

theorem all_adjunction (P : Subfunctor A.obj) (f : A ⟶ B) (Q : Subfunctor B.obj) :
    Q ≤ all P f ↔ Q.preimage f.hom ≤ P := by
  constructor
  · intro h U a ha
    apply h U ha (𝟙 U) a
    rw [B.obj.map_id]
    rfl
  · intro h U b hb V g a ha
    apply h V
    change Q.obj V (f.hom.app V a)
    rw [ha]
    exact Q.map g hb

theorem all_closed (P : Subfunctor A.obj) (f : A ⟶ B) (hP : Closed P) :
    Closed (all P f) := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).mp A.property
  have hB := (isSheaf_iff_isSheaf_of_type _ _).mp B.property
  apply (Subfunctor.isSheaf_iff _ hB).mpr
  intro U b hb V g a ha
  apply (Subfunctor.isSheaf_iff P hA).mp hP V a
  apply J.superset_covering _ (J.pullback_stable g.unop hb)
  intro W k hk
  change (all P f).obj (op W) (B.obj.map (k ≫ g.unop).op b) at hk
  apply hk (𝟙 _) (A.obj.map k.op a)
  rw [B.obj.map_id]
  change f.hom.app (op W) (A.obj.map k.op a) = B.obj.map (k ≫ g.unop).op b
  rw [NatTrans.naturality_apply, ha]
  simp

/-- Universal quantification commutes with actual pullback, including arbitrary
parameter maps rather than only arrows of the site. -/
theorem all_beck_chevalley (P : Subfunctor A.obj)
    {g' : A' ⟶ A} {f' : A' ⟶ B'} {f : A ⟶ B} {g : B' ⟶ B}
    (sq : IsPullback g' f' f g) :
    (all P f).preimage g.hom = all (P.preimage g'.hom) f' := by
  ext U b
  constructor
  · intro h V k a ha
    apply h k (g'.hom.app V a)
    have hc := congrArg (fun t => t.hom.app V a) sq.w
    change f.hom.app V (g'.hom.app V a) = g.hom.app V (f'.hom.app V a) at hc
    rw [hc, ha, NatTrans.naturality_apply]
  · intro h V k a ha
    have he : f.hom.app V a = g.hom.app V (B'.obj.map k b) := by
      rw [NatTrans.naturality_apply]
      exact ha
    obtain ⟨a', hga, hfa⟩ := Limits.Types.exists_of_isPullback
      (SheafImage.sections_isPullback sq V) a (B'.obj.map k b) he
    have hp := h k a' hfa
    change P.obj V (g'.hom.app V a') at hp
    rwa [hga] at hp

theorem all_identity (P : Subfunctor A.obj) : all P (𝟙 A) = P := by
  apply le_antisymm
  · exact (all_adjunction P (𝟙 A) (all P (𝟙 A))).mp le_rfl
  · apply (all_adjunction P (𝟙 A) P).mpr
    exact le_rfl

theorem all_comp (P : Subfunctor A.obj) (f : A ⟶ B) (g : B ⟶ B') :
    all P (f ≫ g) = all (all P f) g := by
  apply le_antisymm
  · apply (all_adjunction _ g _).mpr
    apply (all_adjunction _ f _).mpr
    exact (all_adjunction P (f ≫ g) _).mp le_rfl
  · apply (all_adjunction _ (f ≫ g) _).mpr
    exact (all_adjunction _ f _).mp ((all_adjunction _ g _).mp le_rfl)

end SquareKit.SheafPredicate
