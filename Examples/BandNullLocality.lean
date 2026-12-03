import Examples.BandGeometry
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! # Carrier sheaf gluing does not imply null locality

On a discrete two-point space the global sections carry the ZMod2 null
relation, while proper opens use the larger Krasner relation pointwise.
The underlying monoid presheaf is the sheaf of all functions. Its band
presheaf fails the sheaf condition on the two singleton opens.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Applications.Matroid.Coefficients PointedMonoidAlgebra
namespace Examples.BandNullLocality
open Examples.BandGeometry

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩
abbrev X : TopCat := TopCat.of Bool

/-- Sections retain the same functions on every open; only nullity varies. -/
def Sections (U : Opens X) := U → ZMod 2
instance (U : Opens X) : CommMonoidWithZero (Sections U) :=
  inferInstanceAs (CommMonoidWithZero (U → ZMod 2))

@[simp] theorem zero_apply (U : Opens X) (p : U) : (0 : Sections U) p = 0 := rfl
@[simp] theorem mul_apply (U : Opens X) (f g : Sections U) (p : U) : (f*g) p = f p * g p := rfl

instance (U : Opens X) : NullRelation (Sections U) := by
  classical
  exact ⟨fun s => ∀ p : U, if U = ⊤ then IsNull (s.map (fun f => f p))
    else IsNull (s.map (fun f => support (f p)))⟩

instance (U : Opens X) : Band (Sections U) where
  empty p := by split <;> exact null_empty
  zero_cons s := by
    constructor
    · intro h p
      have hp := h p
      split_ifs at hp ⊢ <;> simpa only [Multiset.map_cons, zero_apply, Hom.map_zero, null_zero_cons] using hp
    · intro h p
      have hp := h p
      split_ifs at hp ⊢ <;> simpa only [Multiset.map_cons, zero_apply, Hom.map_zero, null_zero_cons] using hp
  add hs ht p := by
    have hsp := hs p
    have htp := ht p
    split_ifs at hsp htp ⊢ <;> simpa only [Multiset.map_add] using Band.add hsp htp
  scale a {s} hs p := by
    have hp := hs p
    split_ifs at hp ⊢
    · simpa only [Multiset.map_map, Function.comp_def, mul_apply] using Band.scale (a p) hp
    · simpa only [Multiset.map_map, Function.comp_def, mul_apply, Hom.map_mul] using Band.scale (support (a p)) hp
  unique_partner a := by
    let b : Sections U := fun p => -(a p)
    refine ⟨b,?_,?_⟩
    · intro p
      split_ifs
      · simpa only [Multiset.map_cons,Multiset.map_zero,ring_negative] using Band.null_pair (a p)
      · have h := support.map_null (Band.null_pair (a p))
        simp only [Multiset.map_cons,Multiset.map_zero,ring_negative] at h
        exact h
    · intro c hc
      funext p
      have hp := hc p
      split_ifs at hp
      · exact Band.eq_negative hp |>.trans (ring_negative (ZMod 2) (a p))
      · apply support_bijective.injective
        have he := Band.eq_negative hp
        exact he.trans ((support.map_bandNegative (a p)).symm.trans
          (congrArg support (ring_negative (ZMod 2) (a p))))

/-- Restriction preserves the enlarged relations on proper opens. -/
def restrict {U V : Opens X} (i : U ⟶ V) : Hom (Sections V) (Sections U) where
  toFun f p := f ⟨p.val,i.le p.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_null := by
    intro s hs p
    have hp := hs ⟨p.val,i.le p.property⟩
    by_cases hV : V = ⊤
    · by_cases hU : U = ⊤
      · simpa only [ite_eq_left hU,ite_eq_left hV,Multiset.map_map,Function.comp_def] using hp
      · have hn := support.map_null (by simpa only [ite_eq_left hV] using hp)
        simp only [Multiset.map_map,Function.comp_def] at hn
        simp only [ite_eq_right hU,Multiset.map_map,Function.comp_def]
        exact hn
    · have hU : U ≠ ⊤ := fun hu => hV (top_le_iff.mp (hu ▸ i.le))
      simpa only [ite_eq_right hU,ite_eq_right hV,Multiset.map_map,Function.comp_def] using hp

/-- The actual band presheaf, with function restriction maps. -/
def presheaf : TopCat.Presheaf BandCat X where
  obj U := .of (Sections U.unop)
  map i := restrict i.unop
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

/-- Its underlying monoid presheaf has ordinary unique function gluing. -/
theorem underlying_isSheaf : TopCat.Presheaf.IsSheaf (presheaf ⋙ BandCat.toPointed) := by
  apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
    (Opens.grothendieckTopology X) (presheaf ⋙ BandCat.toPointed)
    (forget PointedCommMonCat)).mpr
  exact (TopCat.sheafToType X (ZMod 2)).property

/-- The singleton opens form the separating cover. -/
def single (b : Bool) : Opens X := ⟨{b},isOpen_discrete _⟩

theorem single_ne_top (b : Bool) : single b ≠ ⊤ := by
  intro h
  have hn : (!b) ∈ single b := h ▸ trivial
  cases b <;> simp [single] at hn

theorem single_iSup : iSup single = ⊤ := by
  ext b
  simp [single]

theorem proper_triple_null (U : Opens X) (hU : U ≠ ⊤) :
    IsNull ((1 : Sections U) ::ₘ 1 ::ₘ 1 ::ₘ 0) := by
  intro p
  simp only [ite_eq_right hU,Multiset.map_cons,Multiset.map_zero]
  change IsNull (support 1 ::ₘ support 1 ::ₘ support 1 ::ₘ 0)
  simp [Krasner.null_iff,Hom.map_one,nonzeroCount_cons]

theorem global_triple_not_null : ¬ IsNull ((1 : Sections ⊤) ::ₘ 1 ::ₘ 1 ::ₘ 0) := by
  intro h
  have hn := h ⟨false,by trivial⟩
  simp only [Multiset.map_cons,Multiset.map_zero] at hn
  change (1 : ZMod 2) + (1 + (1 + 0)) = 0 at hn
  exact (by decide : ¬ ((1 : ZMod 2) + (1 + (1 + 0)) = 0)) hn

/-- The band sheaf condition would glue a false global null relation. -/
theorem not_isSheaf : ¬ presheaf.IsSheaf := by
  intro h
  let E := BandSpace.ofSheaf (⟨presheaf,h⟩ : TopCat.Sheaf BandCat X)
  have hn := E.locality single (1 ::ₘ 1 ::ₘ 1 ::ₘ 0) (by
    intro b
    simpa only [Multiset.map_cons,Multiset.map_zero,map_one] using proper_triple_null (single b) (single_ne_top b))
  change IsNull ((1 : Sections (iSup single)) ::ₘ 1 ::ₘ 1 ::ₘ 0) at hn
  rw [single_iSup] at hn
  exact global_triple_not_null hn

end Examples.BandNullLocality
