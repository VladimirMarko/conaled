import SquareKit.Internal.Cubical.SmoothDecoderRecovery

/-! Split codes round trip by equality, including all operations.
For a general small display, use the separate pullback comparisons. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection Charts IndexedTree
universe u
variable {Γ : Base.{u}} {S : System.{u} (Site × Cube)}
    (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor) (A : S.Data Γ)

theorem decode_eq : restrict (decoder e) (S.code A) = underlyingAt e A := by
  let R := recovery e A
  have p : ∀ x, (restrict (decoder e) (S.code A)).obj x = (underlyingAt e A).obj x :=
    fun x => ((evaluation e A).obj x).trans
      (congrArg (underlyingAt e A).obj (represented_generic_source x))
  have j (x) : R.hom.app x = eqToHom (p x) := by
    apply ConcreteCategory.hom_ext
    intro a
    have h : ∀ {a b : Type u} (h : a = b) (z : a), HEq ((eqToHom h : a ⟶ b) z) z := by
      intro a b h z
      subst b
      rfl
    exact eq_of_heq (((evaluation e A).component_heq x a).trans (h _ a).symm)
  refine CategoryTheory.Functor.ext p ?_
  intro x y f
  have t := R.hom.naturality f
  rw [j x,j y] at t
  apply (cancel_mono (eqToHom (p y))).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact t

def allFilled : FilledOn filledSystem.{u}.codes := ⟨filledDecode, composition, composition_lawful⟩
def allLocal : LocalOn localSystem.{u}.codes :=
  ⟨⟨localDecode, localComposition, local_lawful⟩, localPatch⟩

theorem chart_code (x : S.codes.Elements) : chart x = S.code x.val := by
  apply NatTrans.ext
  funext J
  apply ConcreteCategory.hom_ext
  intro f
  rfl

variable {Ξ : Large.{u}}
theorem classify_heq :
    HEq (classify e A) (compare (decoder e) (S.code A)) := by
  have q : ∀ (B : Ty Γ) (p : B = restrict (decoder e) (S.code A))
      (m : raisedContext (extension B) ⟶ extension (decoding e)),
      (∀ I (x : (extension B).obj I), (m.app I ⟨x⟩).1 = (S.code A).app I ⟨x.1⟩) →
      (∀ I (x : (extension B).obj I), HEq (m.app I ⟨x⟩).2.down x.2) →
      HEq m (compare (decoder e) (S.code A)) := by
    intro B p m h k
    subst B
    apply heq_of_eq
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    exact Sigma.ext (h I x) (up_heq (k I x))
  exact q _ (decode_eq e A).symm _ (fun _ _ => rfl)
    (fun I x => recovery_inv_heq e A (Γ.elementsMk I x.1) x.2)

theorem view_eq (D : FilledOn Ξ) (s : raisedContext Γ ⟶ Ξ) (T : Filled Γ)
    (m : raisedContext (extension T.family) ⟶ extension (D.family ⋙ uliftFunctor.{u+1,u}))
    (q : IsPullback (presentation.functor.map m) (raise.{u,u+1}.map (display T.family))
      (bigDisplay D.family) (presentation.functor.map s))
    (a : T.family = restrict D.family s) (b : HEq m (compare D.family s))
    (p : Composition.pull D.lawful q = Composition.up T.lawful) :
    D.view s = T := by
  obtain ⟨B,F,h⟩ := T
  change B = _ at a
  subst B
  have j : m = compare D.family s := eq_of_heq b
  subst m
  exact Filled.eq_of_comp ((congrArg Composition.lower p).trans (Composition.up_lower h))

theorem filled_view (T : Filled Γ) : allFilled.view (filledSystem.code T) = T :=
  view_eq allFilled _ T _ (raised_pullback underlying T) (decode_eq underlying T).symm
    (classify_heq underlying T) (recover T)

theorem local_view_eq (D : LocalOn Ξ) (s : raisedContext Γ ⟶ Ξ) (T : Local Γ)
    (m : raisedContext (extension T.family) ⟶ extension (D.family ⋙ uliftFunctor.{u+1,u}))
    (q : IsPullback (presentation.functor.map m) (raise.{u,u+1}.map (display T.family))
      (bigDisplay D.family) (presentation.functor.map s))
    (a : T.family = restrict D.family s) (b : HEq m (compare D.family s))
    (p : Composition.pull D.lawful q = Composition.up T.lawful) (k : D.patch.pull q = T.patch.up) :
    D.view s = T := by
  obtain ⟨⟨B,F,h⟩,R⟩ := T
  change B = _ at a
  subst B
  have j : m = compare D.family s := eq_of_heq b
  subst m
  exact Local.eq_of_operations ((congrArg Composition.lower p).trans (Composition.up_lower h))
    (congrArg Patching.lower k)

theorem local_view (T : Local Γ) : allLocal.view (localSystem.code T) = T :=
  local_view_eq allLocal _ T _ (raised_pullback (forgetPatch ≫ underlying) T)
    (decode_eq (forgetPatch ≫ underlying) T).symm
    (classify_heq (forgetPatch ≫ underlying) T) (local_recover T) (local_patch_recover T)

theorem filled_id : allFilled.{u}.code = 𝟙 _ := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (congrArg allFilled.view (chart_code (S := filledSystem) (filledSystem.codes.elementsMk I x))).trans
    (filled_view x)

theorem local_id : allLocal.{u}.code = 𝟙 _ := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (congrArg allLocal.view (chart_code (S := localSystem) (localSystem.codes.elementsMk I x))).trans
    (local_view x)

def filledEquiv (Γ : Base.{u}) : Filled Γ ≃ (raisedContext Γ ⟶ filledSystem.codes) where
  toFun := filledSystem.code
  invFun := allFilled.view
  left_inv := filled_view
  right_inv c := by rw [← allFilled.code_pre, filled_id, Category.comp_id]

def localEquiv (Γ : Base.{u}) : Local Γ ≃ (raisedContext Γ ⟶ localSystem.codes) where
  toFun := localSystem.code
  invFun := allLocal.view
  left_inv := local_view
  right_inv c := by rw [← allLocal.code_pre, local_id, Category.comp_id]
end SquareKit.Cubical.SmoothModes.Mixed.Decoding
