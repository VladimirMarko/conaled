import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section AlongBaseMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryAlongBaseMap
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (Q : Family (total B))
  {p q : Term A} (h : Term (homogeneousPath A p q)) (FQ : Filling Q)
theorem evaluation : lineMap (homogeneousPathMap f h) = lineMap h ≫ PiDomain.baseMap f := by
  ext I z
  rfl
theorem along_base : along (reindex Q (PiDomain.baseMap f)) h (FQ.reindex (PiDomain.baseMap f)) =
    along Q (homogeneousPathMap f h) FQ := by
  rfl
end SquareKit.Cubical.Presheaf.RecoveryAlongBaseMap

end AlongBaseMap
