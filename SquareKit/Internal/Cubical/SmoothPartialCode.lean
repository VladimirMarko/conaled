import SquareKit.Internal.Cubical.SmoothMatchContexts

/-! The ordinary partial application Code u. Curry the named pair once
and compute its universe element with the second endpoint still open. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Decoding PatchCode SectionSpace
universe u v
variable {F : FlatCodes.{u+1}} (N : PathCode F)

abbrev codeFunctions (F : FlatCodes.{u+1}) :=
  SectionSpace.display (Flat.display F.family) (toUnit _) (toUnit PatchCode.V.{u})

structure PartialCode where
  term : Flat.space F.family ⟶ (SectionSpace.space (Flat.display F.family)
    (toUnit _) (toUnit PatchCode.V.{u})).left
  over : term ≫ codeFunctions F = Flat.display F.family
  computes : atSquare (IsPullback.of_hasPullback (Flat.display F.family) (Flat.display F.family))
    (i := toUnit _) (q := toUnit PatchCode.V.{u}) term over = N.code.outerCode.code

theorem partial_code : Nonempty N.PartialCode := by
  obtain ⟨t, o, e⟩ := atSquare_exists
    (IsPullback.of_hasPullback (Flat.display F.family) (Flat.display F.family))
    (i := toUnit _) (q := toUnit PatchCode.V.{u}) N.code.outerCode.code (by
      apply NatTrans.ext
      funext Z
      exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  exact ⟨⟨t, o, e⟩⟩

namespace PartialCode
open CodeElim
variable {N} (C : N.PartialCode)
    {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {a : Ty α} {y z : Raw α V .ordinary}
    {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    (m : HasType Γ y a.flat) (n : HasType Γ z a.flat)

def atFirst := endpoint F ρ D η m ≫ C.term

theorem atFirst_over : C.atFirst ρ D η m ≫ codeFunctions F = CodeElim.code F ρ D a :=
  (Category.assoc _ _ _).trans ((congrArg (endpoint F ρ D η m ≫ ·) C.over).trans
    (endpoint_over F ρ D η m))

def family := atSquare (reflected F ρ D a) (i := toUnit _) (q := toUnit PatchCode.V.{u})
  (C.atFirst ρ D η m) (C.atFirst_over ρ D η m)

def arguments : CodeElim.space F ρ D a ⟶ args F :=
  pullback.lift (projection F ρ D a ≫ endpoint F ρ D η m) (value F ρ D a)
    ((Category.assoc _ _ _).trans ((congrArg (projection F ρ D a ≫ ·)
      (endpoint_over F ρ D η m)).trans (reflected F ρ D a).w))

theorem family_eq :
    C.family ρ D η m = arguments ρ D η m ≫ N.code.outerCode.code := by
  have e := atSquare_pre (IsPullback.of_hasPullback (Flat.display F.family) (Flat.display F.family))
    (reflected F ρ D a) (endpoint F ρ D η m) (arguments ρ D η m) (endpoint_over F ρ D η m)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (i := toUnit _)
    (q := toUnit PatchCode.V.{u}) C.term C.over
  exact e.trans (congrArg (arguments ρ D η m ≫ ·) C.computes)

theorem atTerm_arguments :
    atTerm F ρ D η a n ≫ arguments ρ D η m = pair F ρ D η m n := by
  apply pullback.hom_ext
  · erw [Category.assoc, arguments, pullback.lift_fst, ← Category.assoc,
      atTerm_over, Category.id_comp, pair, pullback.lift_fst]
  · erw [Category.assoc, arguments, pullback.lift_snd, atTerm, value,
      pullback.lift_snd, pair, pullback.lift_snd]

theorem apply : atTerm F ρ D η a n ≫ C.family ρ D η m =
    pair F ρ D η m n ≫ N.code.outerCode.code := by
  refine (congrArg (atTerm F ρ D η a n ≫ ·) (C.family_eq ρ D η m)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ N.code.outerCode.code) (atTerm_arguments ρ D η m n))

variable (E : β → (K ⟶ F.codes)) (ζ : Env F ρ E Δ) (h : σ.Typed Γ Δ)

theorem atFirst_subst :
    C.atFirst ρ E ζ (m.subst h) = C.atFirst ρ _ (Sub.act F ρ E ζ h) m :=
  congrArg (· ≫ C.term) (endpoint_subst F ρ E ζ h m)

theorem atFirst_pre {L : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    (π : Y ⟶ δ L) (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k) :
    C.atFirst π _ (Env.pre F ρ D π k f e η) m = f ≫ C.atFirst ρ D η m :=
  (congrArg (· ≫ C.term) (endpoint_pre F ρ D π k f e η m)).trans (Category.assoc _ _ _)

end PartialCode
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
