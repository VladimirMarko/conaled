import SquareKit.Internal.Cubical.SelectedEquivalenceIsoSubstitution

section FiberReflexive
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCodeChange
open CategoryTheory EquivalenceIsoTransport
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
theorem forward_refl (ρ : Δ ⟶ total B)
    (z : Term (reindex (fiber f) ρ)) :
    forward (Iso.refl A) (Iso.refl B) f ρ z = z := by
  apply generic_fiber_term_ext f ρ
  · rfl
  · apply heq_of_pathApp_eq
    have h := genericFiberPath_intro f ρ
      (genericFiberFst f ρ z) (forwardPath (Iso.refl A) (Iso.refl B) f ρ z)
    refine (congrArg pathApp h).trans ?_
    apply Term.ext
    intro x
    rfl

theorem fiberIso_refl : fiberIso (Iso.refl A) (Iso.refl B) f = Iso.refl (fiber f) := by
  apply Iso.ext
  let ρ := projection (fiber f)
  let z := generic (fiber f)
  have h := (forward_natural (Iso.refl A) (Iso.refl B) f
    (projection (oldFiber (Iso.refl B) f)) (pair ρ z)
    (generic (oldFiber (Iso.refl B) f))).symm
  have k := h.trans (forward_refl f ρ z)
  ext x c
  exact congrArg (fun t => t.val (extendObj (fiber f) x c)) k
end SquareKit.Cubical.Presheaf.RecoveryCodeChange

end FiberReflexive

section ConjugateReflexive
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B}
theorem contractible_transport_refl (c : HomotopyContractible A) :
    c.transport (Iso.refl A) = c := by
  apply HomotopyContractible.ext_pathApp
  · rfl
  · apply Term.ext
    intro x
    rfl

theorem contractible_reindex_id (c : HomotopyContractible A) :
    c.reindex (𝟙 Γ) = c := by
  apply HomotopyContractible.ext_pathApp
  · rfl
  · apply Term.ext
    intro x
    rfl

theorem conjugate_refl (E : HomotopyEquivalence f) :
    HEq (E.conjugateIso (Iso.refl A) (Iso.refl B)) E := by
  apply heq_of_eq
  apply HomotopyEquivalence.ext
  change (E.fibers.reindex (EquivalenceIsoTransport.targetSub (Iso.refl B))).transport
    (EquivalenceIsoTransport.fiberIso (Iso.refl A) (Iso.refl B) f) = E.fibers
  rw [fiberIso_refl]
  exact (contractible_transport_refl (E.fibers.reindex (𝟙 (total B)))).trans
    (contractible_reindex_id E.fibers)
end SquareKit.Cubical.Presheaf.RecoveryCodeChange

end ConjugateReflexive

section ConjugateCodeChange
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem conjugate_eqToIso_heq (h : A = B) (f : A ⟶ A)
    (E : HomotopyEquivalence f) :
    HEq (E.conjugateIso (eqToIso h).symm (eqToIso h)) E := by
  cases h
  exact conjugate_refl E
theorem conjugate_cast_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (f : A ⟶ A) (g : B ⟶ B) (hg : i.inv ≫ f ≫ i.hom = g)
    (E : HomotopyEquivalence f) :
    HEq ((congrArg HomotopyEquivalence hg).mp (E.conjugateIso i.symm i)) E := by
  refine (cast_heq _ _).trans ?_
  cases hi
  exact conjugate_eqToIso_heq h f E
end SquareKit.Cubical.Presheaf.RecoveryCodeChange

end ConjugateCodeChange

section PresentationObservations
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem term_map_eqToIso_heq (h : A = B) (s : Term A) :
    HEq (Term.map (eqToIso h).hom s) s := by
  cases h
  rfl

theorem conjugate_map_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (f : A ⟶ A) (g : B ⟶ B) (hg : i.inv ≫ f ≫ i.hom = g) : HEq g f := by
  cases hi
  cases h
  cases hg
  rfl

theorem point_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (s : Term A) (t : Term B) (ht : Term.map i.hom s = t) : HEq t s := by
  cases hi
  cases ht
  exact term_map_eqToIso_heq h s

theorem path_map_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    {s t : Term A} (p : Term (homogeneousPath A s t))
    {s' t' : Term B} (q : Term (homogeneousPath B s' t'))
    (hp : pathApp (homogeneousPathMap i.hom p) = pathApp q) : HEq q p := by
  cases hi
  cases h
  apply HEq.symm
  apply heq_of_pathApp_eq
  exact hp
end SquareKit.Cubical.Presheaf.RecoveryCodeChange

end PresentationObservations
