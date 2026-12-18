import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Sites.Types
import SquareKit.SheafPredicate
import Mathlib.CategoryTheory.Adjunction.Limits

/-! A left adjoint to continuous precomposition takes sheafified representables
to sheafified representables. No subcanonicity or flatness is required. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace SquareKit.SheafifiedRepresentable
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

abbrev embed : C ⥤ Sheaf J (Type (max u v)) :=
  uliftYoneda.{max u v} ⋙ presheafToSheaf J _

/-- Uniqueness of the left adjoint on presheaves removes the intermediate
sheafification. The remaining comparison is Yoneda under left Kan extension. -/
def comparison (F : C ⥤ D) [F.IsContinuous J K]
    {L : Sheaf J (Type (max u v)) ⥤ Sheaf K (Type (max u v))}
    (a : L ⊣ F.sheafPushforwardContinuous (Type (max u v)) J K) :
    embed J ⋙ L ≅ F ⋙ embed K := by
  let e : presheafToSheaf J (Type (max u v)) ⋙ L ≅ F.op.lan ⋙ presheafToSheaf K _ :=
    ((sheafificationAdjunction J _).comp a).leftAdjointUniq
      ((F.op.lanAdjunction _).comp (sheafificationAdjunction K _))
  exact Functor.isoWhiskerLeft uliftYoneda.{max u v} e ≪≫
    Functor.isoWhiskerRight (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{u} F).symm (presheafToSheaf K _)

def sections (X : C) (P : Sheaf J (Type (max u v))) :
    ((embed J).obj X ⟶ P) ≃ P.obj.obj (op X) :=
  ((sheafificationAdjunction J _).homEquiv _ _).trans uliftYonedaEquiv.{max u v}

def initial (X : C) (h : ⊥ ∈ J X) : IsInitial ((embed J).obj X) := by
  let i (P : Sheaf J (Type (max u v))) :=
    Types.isTerminalEquivUnique _ (P.isTerminalOfBotCover X h)
  exact IsInitial.ofUniqueHom (fun P => (sections J X P).symm (i P).default)
    (fun P f => (sections J X P).injective (by rw [Equiv.apply_symm_apply]; exact (i P).uniq _))


open SheafPredicate
lemma sections_map {X Y : C} (f : X ⟶ Y) {P : Sheaf J (Type (max u v))}
    (g : (embed J).obj Y ⟶ P) :
    P.obj.map f.op (sections J Y P g) = sections J X P ((embed J).map f ≫ g) := by
  let a := sheafificationAdjunction J (Type (max u v))
  exact (uliftYonedaEquiv_naturality.{max u v} (F := P.obj)
    (a.homEquiv _ _ g) f.op).trans (congrArg uliftYonedaEquiv.{max u v}
      (a.homEquiv_naturality_left (uliftYoneda.{max u v}.map f) g).symm)

lemma sections_app {X : C} {P Q : Sheaf J (Type (max u v))}
    (g : (embed J).obj X ⟶ P) (f : P ⟶ Q) :
    f.hom.app (op X) (sections J X P g) = sections J X Q (g ≫ f) := by
  let a := sheafificationAdjunction J (Type (max u v))
  exact (uliftYonedaEquiv_comp.{max u v} (a.homEquiv _ _ g) f.hom).symm.trans
    (congrArg uliftYonedaEquiv.{max u v} (a.homEquiv_naturality_right g f).symm)


/-- An empty-covered equalizer cannot become the equalizer of identical
maps with nonempty support. The conclusion concerns this particular limit. -/
theorem fails_equalizer (F : C ⥤ D) [F.IsContinuous J K]
    {L : Sheaf J (Type (max u v)) ⥤ Sheaf K (Type (max u v))}
    (a : L ⊣ F.sheafPushforwardContinuous (Type (max u v)) J K)
    {E X Y : C} {f g : X ⟶ Y} {i : E ⟶ X}
    (w : i ≫ f = i ≫ g) (l : IsLimit (Fork.ofι i w))
    (he : ⊥ ∈ J E) (hx : ⊥ ∉ K (F.obj X)) (eq : F.map f = F.map g) :
    ¬ PreservesLimit (parallelPair ((embed J).map f) ((embed J).map g)) L := by
  intro hp
  let e := comparison J K F a
  have eq' : L.map ((embed J).map f) = L.map ((embed J).map g) := by
    apply (cancel_mono (e.hom.app Y)).mp
    exact (e.hom.naturality f).trans
      ((congrArg (fun t => e.hom.app X ≫ (embed K).map t) eq).trans (e.hom.naturality g).symm)
  let l₁ := isLimitForkMapOfIsLimit (embed J) w l
  let l₂ := isLimitForkMapOfIsLimit L _ l₁
  let t := Fork.IsLimit.lift l₂ (𝟙 _) (by rw [eq'])
  have := a.isLeftAdjoint
  let z := IsInitial.isInitialObj L _ (initial J E he)
  let B := subtype _ (bottom_closed (A := (embed K).obj (F.obj X)))
  let s := sections K (F.obj X) B (e.inv.app X ≫ t ≫ z.to B)
  exact hx ((mem_bottom s.val).mp s.property)

end SquareKit.SheafifiedRepresentable
