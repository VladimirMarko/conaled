import Applications.Matroid.ComputedDual

/-! # Puncturing and shortening on the retained label type -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open ColumnReduction Function Set
variable {k E : Type*} [Field k] (C : Submodule k (E → k)) (S : Set E)

/-- Keep the symbols in S without imposing conditions outside S. -/
def puncture : Submodule k (S → k) := LinearMap.range (readCoordinates C S)

/-- Keep words supported on S and remove the other positions. -/
def shortened : Submodule k (S → k) := puncture (shorten C S) S

theorem puncture_eq : puncture C S = C.map (LinearMap.funLeft k k Subtype.val) := by
  rw [puncture,readCoordinates,LinearMap.range_comp,Submodule.range_subtype]

theorem mem_puncture {y : S → k} : y ∈ puncture C S ↔ ∃ x ∈ C, x ∘ Subtype.val = y := by
  rw [puncture_eq]
  exact Submodule.mem_map

abbrev extendWord : (S → k) →ₗ[k] (E → k) := ExtendByZero.linearMap k k Subtype.val

@[simp] theorem extendWord_val (y : S → k) (i : S) : extendWord S y i = y i :=
  Subtype.val_injective.extend_apply y 0 i

theorem extendWord_zero (y : S → k) {i : E} (hi : i ∉ S) : extendWord S y i = 0 :=
  extend_apply' (f := Subtype.val) y 0 i (fun ⟨j,hj⟩ ↦ hi (hj ▸ j.property))

theorem extendWord_supported (y : S → k) : support (extendWord S y) ⊆ S :=
  fun _ hi ↦ by_contra fun h ↦ hi (extendWord_zero S y h)

theorem extendWord_restrict {x : E → k} (hx : support x ⊆ S) :
    extendWord S (x ∘ Subtype.val) = x := by
  funext i
  by_cases hi : i ∈ S
  · exact extendWord_val S _ ⟨i,hi⟩
  exact (extendWord_zero S _ hi).trans (notMem_support.mp (mt (@hx i) hi)).symm

theorem mem_shortened {y : S → k} : y ∈ shortened C S ↔ extendWord S y ∈ C := by
  rw [shortened,mem_puncture]
  constructor
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    rwa [extendWord_restrict S hs]
  intro h
  exact ⟨_,⟨h,extendWord_supported S y⟩,funext (extendWord_val S y)⟩

theorem shortened_le : shortened C S ≤ puncture C S := by
  intro y hy
  exact (mem_puncture C S).mpr ⟨_,(mem_shortened C S).mp hy,funext (extendWord_val S y)⟩

/-- Drop the known zeros from the ambient shortened code. -/
def shortenEquiv : shorten C S ≃ₗ[k] shortened C S where
  toFun x := ⟨readCoordinates _ S x,LinearMap.mem_range_self _ x⟩
  invFun y := ⟨_,(mem_shortened C S).mp y.property,extendWord_supported S y.val⟩
  left_inv x := Subtype.ext (extendWord_restrict S x.property.2)
  right_inv y := Subtype.ext (funext (extendWord_val S y.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shortenEquiv_apply (x : shorten C S) :
    (shortenEquiv C S x).val = x.val ∘ Subtype.val := rfl

@[simp] theorem shortenEquiv_symm_apply (y : shortened C S) :
    ((shortenEquiv C S).symm y).val = extendWord S y.val := rfl

/-- Identify the nested surviving labels with their image in the original ground. -/
def retained (T : Set S) : T ≃ (Subtype.val '' T : Set E) :=
  Equiv.Set.image _ _ Subtype.val_injective

theorem puncture_puncture (T : Set S) :
    puncture (puncture C S) T = (puncture C (Subtype.val '' T)).map
      (LinearEquiv.funCongrLeft k k (retained S T)).toLinearMap := by
  simp only [puncture_eq,← Submodule.map_comp]
  rfl

theorem extendWord_nested (T : Set S) (y : Subtype.val '' T → k) :
    extendWord S (extendWord T (y ∘ retained S T)) = extendWord (Subtype.val '' T) y := by
  funext i
  by_cases hi : i ∈ Subtype.val '' T
  · obtain ⟨a,ha,rfl⟩ := hi
    rw [extendWord_val]
    exact (extendWord_val T _ ⟨a,ha⟩).trans (extendWord_val _ y (retained S T ⟨a,ha⟩)).symm
  rw [extendWord_zero _ y hi]
  by_cases hs : i ∈ S
  · exact (extendWord_val S _ ⟨i,hs⟩).trans
      (extendWord_zero T _ (fun h ↦ hi ⟨⟨i,hs⟩,h,rfl⟩))
  exact extendWord_zero S _ hs

theorem shortened_shortened (T : Set S) :
    shortened (shortened C S) T = (shortened C (Subtype.val '' T)).map
      (LinearEquiv.funCongrLeft k k (retained S T)).toLinearMap := by
  ext y
  let e := LinearEquiv.funCongrLeft k k (retained S T)
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_shortened,mem_shortened,Submodule.mem_map]
  change extendWord S (extendWord T (x ∘ retained S T)) ∈ C ↔
    ∃ z ∈ shortened C (Subtype.val '' T), e z = e x
  simp only [extendWord_nested,mem_shortened,e.injective.eq_iff,exists_eq_right]

end Applications.Matroid.FieldPlucker
