import Applications.Matroid.TractDuality

/-! # Restricting Plücker coordinates to a spanning set of labels -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {r : ℕ}
  {p : PluckerCoordinates F E r} {S : Set E}

/-- The retained labels contain a basis, so the rank can be kept. -/
def Spans (p : PluckerCoordinates F E r) (S : Set E) : Prop :=
  ∃ B ⊆ S, p.IsBase B

private theorem lift_tuple {x : Fin r → E} (h : range x ⊆ S) :
    ∃ y : Fin r → S, Subtype.val ∘ y = x :=
  ⟨fun i ↦ ⟨x i,h (mem_range_self i)⟩,rfl⟩

def restrictTo (p : PluckerCoordinates F E r) (S : Set E) (h : p.Spans S) :
    PluckerCoordinates F S r where
  toFun x := p (Subtype.val ∘ x)
  nonzero := by
    obtain ⟨_,hb,x,rfl,hx⟩ := h
    obtain ⟨y,rfl⟩ := lift_tuple hb
    exact ⟨y,hx⟩
  repeated x i j hij he := p.repeated _ i j hij (congrArg Subtype.val he)
  swap x i j hij := p.swap (Subtype.val ∘ x) i j hij

@[simp] theorem restrictTo_apply (h : p.Spans S) (x : Fin r → S) :
    p.restrictTo S h x = p (Subtype.val ∘ x) := rfl

theorem restrictTo_isBase (h : p.Spans S) (B : Set S) :
    (p.restrictTo S h).IsBase B ↔ p.IsBase (Subtype.val '' B) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact ⟨_,range_comp Subtype.val x,hx⟩
  rintro ⟨x,he,hx⟩
  obtain ⟨y,rfl⟩ := lift_tuple (S := S) (x := x) (by
    rw [he]
    exact image_subset_iff.mpr fun b _ ↦ b.property)
  rw [range_comp] at he
  exact ⟨y,image_injective.mpr Subtype.val_injective he,hx⟩

theorem Bounded.restrictTo {m : ℕ} (hp : p.Bounded m) (h : p.Spans S) :
    (p.restrictTo S h).Bounded m := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    have he : (p.restrictTo S h).relationTerms x y =
        p.relationTerms (Subtype.val ∘ x) (Subtype.val ∘ y) := by
      funext k
      simp only [relationTerms,restrictTo_apply,Fin.comp_cons,Function.comp_assoc]
      rfl
    rw [he]
    apply hp
    rw [range_comp,range_comp,← image_sdiff Subtype.val_injective,
      ncard_image_of_injective _ Subtype.val_injective]
    exact hxy

theorem Strong.restrictTo (hp : p.Strong) (h : p.Spans S) :
    (p.restrictTo S h).Strong :=
  (bounded_rank_succ_iff _).mp ((hp.bounded _).restrictTo h)

theorem Weak.restrictTo (hp : p.Weak) (h : p.Spans S) : (p.restrictTo S h).Weak := by
  refine ⟨?_,((p.bounded_three_iff.mpr hp.2).restrictTo h).threeTerm le_rfl⟩
  intro B C hb hc a ha
  rw [restrictTo_isBase] at hb hc
  obtain ⟨b,hb',he⟩ := hp.1 _ _ hb hc a.val (by
    rw [← image_sdiff Subtype.val_injective]
    exact mem_image_of_mem _ ha)
  rw [← image_sdiff Subtype.val_injective] at hb'
  obtain ⟨b,hb',rfl⟩ := hb'
  exact ⟨b,hb',by rw [restrictTo_isBase,image_insert_eq,image_sdiff Subtype.val_injective,
    image_singleton]; exact he⟩

end Applications.Matroid.PluckerCoordinates
