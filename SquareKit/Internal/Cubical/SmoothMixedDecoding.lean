import SquareKit.Internal.Cubical.SmoothMixedCodes
import SquareKit.Internal.Cubical.SmoothTreeRaise
import SquareKit.Internal.Cubical.SmoothTreeSize

/-! The generic decoding map has small fibers. Its pullback along
the code of a display is the original display, explicitly raised. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
variable {S : System.{u} (Site × Cube)} (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    {Γ : Base.{u}} (A : S.Data Γ)

abbrev decoding := decoder e ⋙ uliftFunctor.{u+1,u}
abbrev universal := display (decoding e)
abbrev underlyingAt := e.app (op Γ) A
abbrev decodedAt := tySub (decoding e) (S.code A)

variable {Q : Ty Γ} {U : (raisedContext Γ).Elements ⥤ Type u}
    (R : raisedElements Γ ⋙ U ≅ Q)

abbrev enlarge (U : (raisedContext Γ).Elements ⥤ Type u) := U ⋙ uliftFunctor.{u+1,u}

def totalEquiv (R : raisedElements Γ ⋙ U ≅ Q) (I : (Site × Cube)ᵒᵖ) :
    (raisedContext (extension Q)).obj I ≃ (extension (enlarge U)).obj I where
  toFun x := ⟨⟨x.down.1⟩,⟨R.inv.app (Γ.elementsMk I x.down.1) x.down.2⟩⟩
  invFun y := ⟨⟨y.1.down,R.hom.app (Γ.elementsMk I y.1.down) y.2.down⟩⟩
  left_inv x := by
    rcases x with ⟨⟨w,v⟩⟩
    exact congrArg (fun a => (⟨⟨w,a⟩⟩ : (raisedContext (extension Q)).obj I))
      (ConcreteCategory.congr_hom (R.inv_hom_id_app (Γ.elementsMk I w)) v)
  right_inv y := by
    rcases y with ⟨⟨w⟩,⟨v⟩⟩
    exact congrArg (fun a => (⟨⟨w⟩,⟨a⟩⟩ : (extension (enlarge U)).obj I))
      (ConcreteCategory.congr_hom (R.hom_inv_id_app (Γ.elementsMk I w)) v)

def decodedIso (R : raisedElements Γ ⋙ U ≅ Q) : raisedContext (extension Q) ≅ extension (enlarge U) :=
  NatIso.ofComponents (fun I => (totalEquiv R I).toIso) (by
    intro I J f
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨w,v⟩⟩
    exact congrArg (fun a => (⟨⟨Γ.map f w⟩,⟨a⟩⟩ : (extension (enlarge U)).obj J))
      (R.inv.naturality_apply (ElementFamilies.along Γ f w) v))

theorem decoded_square :
    IsPullback (decodedIso R).hom (raisedSub (p Q))
      (p (enlarge U)) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩

abbrev decodingIso :
    raisedContext (extension (underlyingAt e A)) ≅ extension (decodedAt e A) :=
  decodedIso (U := (S.code A).mapElements ⋙ decoder e) (recovery e A)

def classify := (decodingIso e A).hom ≫ lift (decoding e) (S.code A)

theorem classify_pullback :
    IsPullback (classify e A) (raisedSub (p (underlyingAt e A))) (p (decoding e)) (S.code A) := by
  have h := (decoded_square (U := (S.code A).mapElements ⋙ decoder e) (recovery e A)).paste_horiz
    (extension_pullback (decoding e) (S.code A))
  rw [Category.id_comp] at h
  exact h

theorem raised_pullback :
    IsPullback (presentation.functor.map (classify e A))
      (raise.{u,u+1}.map (display (underlyingAt e A)))
      (universal e) (presentation.functor.map (S.code A)) :=
  (classify_pullback e A).map _

theorem universal_small : SmallFibers.{u+1,u} (universal e) := by
  intro X I w
  let J := op (X.unop,I.unop)
  let Fiber := {a : (extension (decoding e)).obj J // a.1 = w}
  let pack : (decoder e).obj (S.codes.elementsMk J w) → Fiber :=
    fun a => ⟨⟨w,⟨a⟩⟩,rfl⟩
  apply small_of_surjective (f := pack)
  rintro ⟨⟨v,⟨a⟩⟩,h⟩
  change v = w at h
  subst v
  exact ⟨a,rfl⟩

variable {V W : Ordinary.{u}} (π : V ⟶ W)
theorem inverse_square :
    IsPullback (totalIso π).inv π (display (fiber π)) (presentation.counitIso.app W).inv := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Iso.inv_comp_eq, ← Category.assoc, (total_square π).w, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem local_pullback (R : IndexedTree.Patching (IndexedTree.Projection.ofMap π))
    {F : Composition π} (hF : F.Lawful) :
    let D := ofLocal π R hF
    let forget := forgetPatch ≫ underlying
    IsPullback (raise.{u,u+1}.map (totalIso π).inv ≫ presentation.functor.map (classify forget D))
      (raise.map π) (universal forget)
      (raise.map (presentation.counitIso.app W).inv ≫ presentation.functor.map (localSystem.code D)) :=
  ((inverse_square π).map raise.{u,u+1}).paste_horiz (raised_pullback (forgetPatch ≫ underlying)
    (ofLocal π R hF))

theorem filled_pullback {F : Composition π} (hF : F.Lawful) :
    let D := ofComposition π hF
    IsPullback (raise.{u,u+1}.map (totalIso π).inv ≫ presentation.functor.map (classify underlying D))
      (raise.map π) (universal underlying)
      (raise.map (presentation.counitIso.app W).inv ≫ presentation.functor.map (filledSystem.code D)) :=
  ((inverse_square π).map raise.{u,u+1}).paste_horiz (raised_pullback underlying
    (ofComposition π hF))

theorem recover_comp {F : Composition π} (hF : F.Lawful) :
    Composition.pull (ofComposition π hF).lawful (inverse_square π) = F := by
  change Composition.pull (Composition.pull_lawful hF (total_square π)) _ = _
  rw [Composition.pull_paste]
  have h {α : V ⟶ V} {σ : W ⟶ W} (a : α = 𝟙 _) (b : σ = 𝟙 _) (e : IsPullback α π π σ) :
      Composition.pull hF e = F := by
    subst α σ
    exact Composition.pull_id hF e
  exact h (Iso.inv_hom_id _) (Iso.inv_hom_id _) _

theorem recover_patch (R : IndexedTree.Patching (IndexedTree.Projection.ofMap π))
    {F : Composition π} (hF : F.Lawful) :
    (ofLocal π R hF).patch.pull (inverse_square π) = R := by
  change (R.pull (total_square π)).pull _ = _
  rw [IndexedTree.Patching.pull_paste]
  have h {α : V ⟶ V} {σ : W ⟶ W} (a : α = 𝟙 _) (b : σ = 𝟙 _) (e : IsPullback α π π σ) :
      R.pull e = R := by
    subst α σ
    exact R.pull_id e
  exact h (Iso.inv_hom_id _) (Iso.inv_hom_id _) _

end SquareKit.Cubical.SmoothModes.Mixed
