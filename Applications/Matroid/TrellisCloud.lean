import Applications.Matroid.TrellisPlanes
import Applications.Matroid.TrellisSimple

/-! # Extending a binary column space by shared coordinates -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud
open SyndromeDecoder Module Submodule Set

abbrev Vec (r : ℕ) := Fin (r+1) → Bit
abbrev Space (r : ℕ) := Submodule Bit (Vec r)

variable (r t : ℕ)

/-- The first projection retains the original columns. The kernel supplies
extra coordinates common to all enlarged subspaces. -/
def splitSpace : Vec (r+t) ≃ₗ[Bit] Vec r × (Fin t → Bit) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod,finrank_pi,finrank_pi,finrank_pi]
    simp only [Fintype.card_fin]; omega)

def proj : Vec (r+t) →ₗ[Bit] Vec r :=
  (LinearMap.fst _ _ _).comp (splitSpace r t).toLinearMap

def sectionMap : Vec r →ₗ[Bit] Vec (r+t) :=
  (splitSpace r t).symm.toLinearMap.comp (LinearMap.inl _ _ _)

@[simp] theorem project (x : Vec r) : proj r t (sectionMap r t x) = x :=
  congrArg Prod.fst ((splitSpace r t).apply_symm_apply (x,0))

def extra := LinearMap.ker (proj r t)

variable {r}

def base (X : Space r) := X.map (sectionMap r t)
def hull (X : Space r) := X.comap (proj r t)
def through (x : Vec r) := hull t (Bit ∙ x)

theorem base_le (X : Space r) : base t X ≤ hull t X := by
  rintro _ ⟨x,hx,rfl⟩
  exact show proj r t (sectionMap r t x) ∈ X by rwa [project]

theorem extra_le (X : Space r) : extra r t ≤ hull t X := by
  intro x hx
  exact show proj r t x ∈ X by rw [LinearMap.mem_ker.mp hx]; exact X.zero_mem

theorem hull_eq (X : Space r) : hull t X = base t X ⊔ extra r t := by
  refine le_antisymm ?_ (sup_le (base_le _ _) (extra_le _ _))
  intro x hx
  refine mem_sup.mpr ⟨_,⟨proj r t x,hx,rfl⟩,x - sectionMap r t (proj r t x),?_,add_sub_cancel _ _⟩
  rw [extra,LinearMap.mem_ker,map_sub,project,sub_self]

theorem rank_extra : finrank Bit (extra r t) = t := by
  have h := LinearMap.finrank_range_add_finrank_ker (proj r t)
  have hu : LinearMap.range (proj r t) = ⊤ :=
    LinearMap.range_eq_top.mpr fun x => ⟨_,project r t x⟩
  rw [hu,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
  unfold extra
  omega

theorem rank_base (X : Space r) : finrank Bit (base t X) = finrank Bit X := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  have he : (base t X).map (proj r t) = X := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [project]
    exact fun hx => ⟨_,⟨x,hx,rfl⟩,project _ _ x⟩
  calc
    _ = finrank Bit ((base t X).map (proj r t)) := by rw [he]
    _ ≤ _ := Submodule.finrank_map_le _ _

theorem rank_hull (X : Space r) : finrank Bit (hull t X) = finrank Bit X + t := by
  have h := finrank_sup_add_finrank_inf_eq (base t X) (extra r t)
  have he : base t X ⊓ extra r t = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨x,_,rfl⟩,hx⟩
    change proj r t (sectionMap r t x) = 0 at hx
    rw [project] at hx
    rw [hx,map_zero]; exact zero_mem _
  rwa [← hull_eq,he,finrank_bot,add_zero,rank_base,rank_extra] at h

theorem hull_sup (X Y : Space r) : hull t (X ⊔ Y) = hull t X ⊔ hull t Y := by
  rw [hull_eq,hull_eq,hull_eq,base,base,base,Submodule.map_sup]
  rw [sup_sup_sup_comm (map _ X) (extra r t),sup_idem]

theorem hull_top : hull t (⊤ : Space r) = ⊤ := comap_top _

theorem through_le {X : Space r} {x : Vec r} (hx : x ∈ X) : through t x ≤ hull t X :=
  comap_mono (span_le.mpr (singleton_subset_iff.mpr hx))

theorem rank_through {x : Vec r} (hx : x ≠ 0) : finrank Bit (through t x) = 1+t := by
  rw [through,rank_hull,finrank_span_singleton hx]

theorem section_mem (x : Vec r) : sectionMap r t x ∈ through t x := by
  change proj r t (sectionMap r t x) ∈ Bit ∙ x
  rw [project]; exact mem_span_singleton_self _

end Applications.Matroid.TrellisOrder.Cloud
