import Applications.Matroid.OrderedCharts

/-! # Primitive ordered tuples modulo a common unit -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients
universe u v w
variable {E : Type u} {r : ℕ} {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C]

/-- On the empty spectrum generation is vacuous, even for an empty index type. -/
def Point.Primitive (p : Point B E r) : Prop := Subsingleton B ∨ ∃ j, IsUnit (p.val j)

abbrev Primitive (B : Type v) [CommMonoidWithZero B] [NullRelation B] [Band B]
    (E : Type u) (r : ℕ) := {p : Point B E r // p.Primitive}

theorem Point.primitive_iff [Nontrivial B] (p : Point B E r) :
    p.Primitive ↔ ∃ j, IsUnit (p.val j) :=
  or_iff_right (not_subsingleton B)

theorem Point.Primitive.map {p : Point B E r} (h : p.Primitive) (f : Hom B C) :
    (p.map f).Primitive := by
  rcases h with h|⟨j,hj⟩
  · exact Or.inl (subsingleton_of_zero_eq_one
      (f.map_zero.symm.trans ((congrArg f (h.elim 0 1)).trans f.map_one)))
  exact Or.inr ⟨j,hj.map f.toMonoidWithZeroHom⟩

def Primitive.map (f : Hom B C) (p : Primitive B E r) : Primitive C E r :=
  ⟨p.val.map f,p.property.map f⟩

def Chart.primitive {j : Fin r → E} (q : Chart j B) : Primitive B E r :=
  ⟨q.val,Or.inr ⟨j,q.property.symm ▸ isUnit_one⟩⟩

def Primitive.CommonUnit (p q : Primitive B E r) : Prop := ∃ a : Bˣ, p.val = q.val.scale (a : B)

theorem Primitive.commonUnit_iff (p q : Primitive B E r) :
    p.CommonUnit q ↔ ∃ a : Bˣ, ∀ i, p.val.val i = a.val * q.val.val i := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun i => congrArg (fun t : Point B E r => t.val i) h⟩
  rintro ⟨a,h⟩
  exact ⟨a,Point.ext h⟩

instance Primitive.setoid : Setoid (Primitive B E r) where
  r := Primitive.CommonUnit
  iseqv := {
    refl p := ⟨1,Point.ext fun i => (one_mul (p.val.val i)).symm⟩
    symm := by
      rintro p q ⟨a,h⟩
      refine ⟨a⁻¹,?_⟩
      rw [h]
      apply Point.ext
      intro i
      change _ = (↑a⁻¹ : B) * (↑a * q.val.val i)
      rw [← mul_assoc,Units.inv_mul,one_mul]
    trans := by
      rintro p q t ⟨a,h⟩ ⟨b,g⟩
      refine ⟨a*b,?_⟩
      rw [h,g]
      exact Point.ext fun i => (mul_assoc (a : B) (b : B) (t.val.val i)).symm }

theorem Primitive.CommonUnit.map {p q : Primitive B E r} (h : p.CommonUnit q) (f : Hom B C) :
    (p.map f).CommonUnit (q.map f) := by
  obtain ⟨a,ha⟩ := (commonUnit_iff p q).mp h
  refine (commonUnit_iff _ _).mpr ⟨Units.map f.toMonoidWithZeroHom.toMonoidHom a,fun i => ?_⟩
  change f (p.val.val i) = f a * f (q.val.val i)
  rw [ha,map_mul]

def PrimitiveClass (B : Type v) [CommMonoidWithZero B] [NullRelation B] [Band B]
    (E : Type u) (r : ℕ) := Quotient (Primitive.setoid (B := B) (E := E) (r := r))

def Primitive.toClass (p : Primitive B E r) : PrimitiveClass B E r := Quotient.mk _ p

theorem Primitive.toClass_eq (p q : Primitive B E r) :
    p.toClass = q.toClass ↔ p.CommonUnit q := Quotient.eq

theorem Primitive.normalize_class (p : Primitive B E r) (j : Fin r → E) (h : IsUnit (p.val.val j)) :
    (p.val.normalize j h).primitive.toClass = p.toClass :=
  Quotient.sound ⟨h.unit⁻¹,rfl⟩

def PrimitiveClass.map (f : Hom B C) : PrimitiveClass B E r → PrimitiveClass C E r :=
  Quotient.map (Primitive.map f) (fun _ _ h => Primitive.CommonUnit.map h f)

theorem PrimitiveClass.map_id (p : PrimitiveClass B E r) : map (Hom.id B) p = p := by
  refine Quotient.inductionOn p ?_
  intro q
  rfl

theorem PrimitiveClass.map_comp {D : Type*} [CommMonoidWithZero D] [NullRelation D] [Band D]
    (f : Hom B C) (g : Hom C D) (p : PrimitiveClass B E r) :
    map (g.comp f) p = map g (map f p) := by
  refine Quotient.inductionOn p ?_
  intro q
  rfl

/-- The set of nonzero ordered minors descends through common scaling. -/
def PrimitiveClass.support (p : PrimitiveClass B E r) : Set (Fin r → E) :=
  Quotient.lift (fun q : Primitive B E r => {i | q.val.val i ≠ 0}) (by
    intro a b h
    obtain ⟨u,hu⟩ := (Primitive.commonUnit_iff a b).mp h
    ext i
    change a.val.val i ≠ 0 ↔ b.val.val i ≠ 0
    rw [hu]
    apply not_congr
    constructor
    · intro he
      have := congrArg (fun x : B => (↑u⁻¹ : B) * x) he
      simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] using this
    · intro he; rw [he,mul_zero]) p

theorem PrimitiveClass.support_map_subset (f : Hom B C) (p : PrimitiveClass B E r) :
    (p.map f).support ⊆ p.support := by
  refine Quotient.inductionOn p ?_
  intro q i
  change f (q.val.val i) ≠ 0 → q.val.val i ≠ 0
  exact fun h he => h (he ▸ f.map_zero)

theorem Primitive.support_map_eq_iff (f : Hom B C) (p : Primitive B E r) :
    (p.toClass.map f).support = p.toClass.support ↔
      ∀ i, f (p.val.val i) = 0 → p.val.val i = 0 := by
  rw [Set.Subset.antisymm_iff, and_iff_right (PrimitiveClass.support_map_subset f p.toClass)]
  change (∀ ⦃i⦄, p.val.val i ≠ 0 → f (p.val.val i) ≠ 0) ↔ _
  simp only [Ne,not_imp_not]

section Idyll
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

omit [Tract F] in
theorem primitive_iff_nonzero (q : Point F E r) : q.Primitive ↔ q.Nonzero := by
  simp only [Point.primitive_iff,isUnit_iff_ne_zero,Point.Nonzero]

def Primitive.projective (q : Primitive F E r) : StrongCoefficientMatroid F E r :=
  project ⟨q.val,(primitive_iff_nonzero _).mp q.property⟩

def primitiveProjectiveEquiv : PrimitiveClass F E r ≃ StrongCoefficientMatroid F E r :=
  Equiv.ofBijective (Quotient.lift Primitive.projective (fun _ _ h => (project_eq_iff _ _).mpr h)) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro p q h
      exact Quotient.sound ((project_eq_iff _ _).mp h)
    intro P
    obtain ⟨q,rfl⟩ := project_surjective P
    exact ⟨Primitive.toClass ⟨q.val,(primitive_iff_nonzero _).mpr q.property⟩,rfl⟩)

theorem primitiveProjectiveEquiv_map (f : Hom F G) (p : PrimitiveClass F E r) :
    primitiveProjectiveEquiv (p.map f) = StrongCoefficientMatroid.map f (primitiveProjectiveEquiv p) := by
  refine Quotient.inductionOn p ?_
  intro q
  rfl

end Idyll
end Applications.Matroid.PluckerBand
