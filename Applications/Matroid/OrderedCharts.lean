import Applications.Matroid.PluckerBand
import Applications.Matroid.BandNormalization
import Applications.Matroid.PluckerCharts

/-! # Normalized ordered Plücker charts over bands -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients Coefficients.Band Equiv
universe u v w
variable {E : Type u} {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C] {r : ℕ}
  {j k l : Fin r → E}

/-- A chart fixes the value of one ordered minor, even in a trivial band. -/
abbrev Chart (j : Fin r → E) (B : Type v) [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {q : Point B E r // q.val j = 1}

def Chart.map (f : Hom B C) (q : Chart j B) : Chart j C :=
  ⟨q.val.map f, (congrArg f q.property).trans f.map_one⟩

def chartRelations (j : Fin r → E) (s : Multiset (FreeBand.Carrier (Fin r → E))) : Prop :=
  relations E r s ∨ s = FreeBand.generator _ j ::ₘ negative 1 ::ₘ 0

abbrev ChartAlgebra (j : Fin r → E) := FreeBand.Presented (chartRelations j)

def chartCoordinate (j i : Fin r → E) : ChartAlgebra j :=
  (NullIdeal.generated (chartRelations j)).quotientMap (FreeBand.generator _ i)

private theorem chart_iff (j : Fin r → E) (q : (Fin r → E) → B) :
    FreeBand.Satisfies (chartRelations j) q ↔ FreeBand.Satisfies (relations E r) q ∧ q j = 1 := by
  have hn : IsNull ((FreeBand.generator _ j ::ₘ negative 1 ::ₘ 0).map (FreeBand.evaluate q)) ↔
      q j = 1 := by
    simp only [Multiset.map_cons,Multiset.map_zero,FreeBand.evaluate_generator,
      Hom.map_bandNegative,Hom.map_one,PluckerCharts.null_difference_iff]
  constructor
  · intro h
    exact ⟨fun s hs => h s (.inl hs),hn.mp (h _ (.inr rfl))⟩
  · rintro ⟨h,hj⟩ s (hs|rfl)
    · exact h s hs
    · exact hn.mpr hj

def chartHomEquiv (j : Fin r → E) : Hom (ChartAlgebra j) B ≃ Chart j B :=
  (FreeBand.presentedHomEquiv (chartRelations j)).trans
    { toFun := fun q =>
        let h := (chart_iff j q.val).mp q.property
        let p := (satisfies_iff _).mp h.1
        ⟨⟨q.val,p.1,p.2.1,p.2.2⟩,h.2⟩
      invFun := fun q => ⟨q.val.val,(chart_iff j _).mpr
        ⟨(satisfies_iff _).mpr ⟨q.val.repeated,q.val.swap,q.val.strong⟩,q.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem chartHomEquiv_apply (f : Hom (ChartAlgebra j) B) (i : Fin r → E) :
    (chartHomEquiv j f).val.val i = f (chartCoordinate j i) := rfl

@[simp] theorem chartHomEquiv_symm_coordinate (q : Chart j B) (i : Fin r → E) :
    (chartHomEquiv j).symm q (chartCoordinate j i) = q.val.val i :=
  congrArg (fun p : Chart j B => p.val.val i) ((chartHomEquiv j).apply_symm_apply q)

theorem chartHomEquiv_natural (f : Hom (ChartAlgebra j) B) (g : Hom B C) :
    chartHomEquiv j (g.comp f) = (chartHomEquiv j f).map g := rfl

@[simp] theorem chartCoordinate_self (j : Fin r → E) : chartCoordinate j j = 1 :=
  (chartHomEquiv j (Hom.id _)).property

def Point.normalize (q : Point B E r) (j : Fin r → E) (h : IsUnit (q.val j)) : Chart j B :=
  ⟨q.scale (↑h.unit⁻¹ : B),h.val_inv_mul⟩

theorem Point.normalize_apply (q : Point B E r) (j : Fin r → E) (h : IsUnit (q.val j))
    (i : Fin r → E) : (q.normalize j h).val.val i = UnitRatio.value (q.val i) h :=
  mul_comm _ _

theorem Point.normalize_unit (q : Point B E r) (hk : IsUnit (q.val k)) (hl : IsUnit (q.val l)) :
    IsUnit ((q.normalize k hk).val.val l) := by
  rw [normalize_apply]
  exact UnitRatio.unit hk hl

theorem Point.normalize_twice (q : Point B E r) (hk : IsUnit (q.val k)) (hl : IsUnit (q.val l)) :
    (q.normalize k hk).val.normalize l (q.normalize_unit hk hl) = q.normalize l hl := by
  apply Subtype.ext
  apply Point.ext
  intro i
  simp only [normalize_apply]
  exact UnitRatio.trans _ hk hl

theorem Point.normalize_map (q : Point B E r) (hk : IsUnit (q.val k)) (f : Hom B C) :
    (q.normalize k hk).map f = (q.map f).normalize k (hk.map f.toMonoidWithZeroHom) := by
  apply Subtype.ext
  apply Point.ext
  intro i
  change f ((q.normalize k hk).val.val i) = _
  rw [normalize_apply]
  exact (UnitRatio.map f.toMonoidHom _ hk).trans
    ((q.map f).normalize_apply k (hk.map f.toMonoidWithZeroHom) i).symm

theorem Chart.normalize_self (q : Chart j B) (h : IsUnit (q.val.val j)) :
    q.val.normalize j h = q := by
  apply Subtype.ext
  apply Point.ext
  intro i
  rw [Point.normalize_apply]
  exact UnitRatio.one _ h q.property

theorem Point.permute (q : Point B E r) (j : Fin r → E) (σ : Perm (Fin r)) :
    q.val (j ∘ σ) = FreeBand.signMap (Perm.sign σ) * q.val j := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ a b hab ih =>
    change q.val ((j ∘ σ) ∘ Equiv.swap a b) = _
    rw [q.swap _ a b hab,negative_eq_mul,ih,Perm.sign_mul,Perm.sign_swap hab,
      map_mul,FreeBand.signMap_neg_one]
    ac_rfl

theorem Chart.permute_unit (q : Chart j B) (σ : Perm (Fin r)) :
    IsUnit (q.val.val (j ∘ σ)) := by
  rw [q.val.permute,q.property,mul_one]
  exact (Group.isUnit _).map FreeBand.signMap

theorem Chart.permute (q : Chart j B) (σ : Perm (Fin r)) :
    (q.val.normalize (j ∘ σ) (q.permute_unit σ)).val =
      q.val.scale (FreeBand.signMap (Perm.sign σ)) := by
  have hu : (↑(q.permute_unit σ).unit⁻¹ : B) = FreeBand.signMap (Perm.sign σ) := by
    apply (q.permute_unit σ).mul_right_inj.mp
    rw [IsUnit.mul_val_inv, q.val.permute, q.property, mul_one,← map_mul,Int.units_mul_self,map_one]
  unfold Point.normalize
  exact congrArg (fun b => q.val.scale b) hu

theorem Chart.injective [Nontrivial B] (q : Chart j B) : Function.Injective j := by
  intro a b h
  by_contra hn
  exact one_ne_zero (q.property.symm.trans (q.val.repeated _ _ _ hn h))

theorem Chart.overrank [Fintype E] [Nontrivial B] (h : Fintype.card E < r) :
    IsEmpty (Chart j B) :=
  ⟨fun q => h.not_ge (by simpa using Fintype.card_le_of_injective j q.injective)⟩

instance [Subsingleton B] : Unique (Chart j B) where
  default := ⟨vertex _ _ _,Subsingleton.elim _ _⟩
  uniq _ := Subsingleton.elim _ _

abbrev emptyTuple (j : Fin 0 → E) : Unique (Chart j B) where
  default := ⟨rankZeroEquiv.symm 1,rfl⟩
  uniq q := Subtype.ext (Point.ext fun i => by rw [Subsingleton.elim i j,q.property]; rfl)

section Idyll
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

def Chart.project (q : Chart j F) : StrongCoefficientMatroid F E r :=
  PluckerBand.project ⟨q.val,j,q.property.symm ▸ one_ne_zero⟩

theorem Chart.project_normalize (q : {q : Point F E r // q.Nonzero}) (h : IsUnit (q.val.val j)) :
    (q.val.normalize j h).project = PluckerBand.project q :=
  (project_eq_iff _ _).mpr ⟨h.unit⁻¹,rfl⟩

theorem Chart.project_injective : Function.Injective (Chart.project (F := F) (j := j)) := by
  intro p q h
  obtain ⟨u,hu⟩ := (project_eq_iff _ _).mp h
  change p.val = q.val.scale u.val at hu
  have he := congrArg (fun x : Point F E r => x.val j) hu
  change p.val.val j = u.val * q.val.val j at he
  rw [p.property,q.property,mul_one] at he
  apply Subtype.ext
  rw [hu,← he]
  exact Point.ext fun _ => one_mul _

theorem Chart.covers [Finite E] (P : StrongCoefficientMatroid F E r) :
    P ∈ Set.range (Chart.project (j := j)) ↔ P.native.IsBase (Set.range j) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨j,rfl,show q.val.val j ≠ 0 by rw [q.property]; exact one_ne_zero⟩
  obtain ⟨q,rfl⟩ := project_surjective P
  intro hb
  have hn : q.val.val j ≠ 0 := ((strongEquiv q).val.isBase_range j).mp hb
  exact ⟨q.val.normalize j (isUnit_iff_ne_zero.mpr hn),project_normalize q _⟩

theorem Chart.project_eq_iff (p : Chart j F) (q : Chart k F) :
    p.project = q.project ↔ ∃ h : IsUnit (p.val.val k), p.val.normalize k h = q := by
  let u : {q : Point F E r // q.Nonzero} := ⟨p.val,j,p.property.symm ▸ one_ne_zero⟩
  constructor
  · intro he
    obtain ⟨a,ha⟩ := (PluckerBand.project_eq_iff _ _).mp he
    have hk : IsUnit (p.val.val k) := by
      change p.val = q.val.scale a.val at ha
      rw [ha]
      change IsUnit (a.val * q.val.val k)
      rw [q.property,mul_one]
      exact a.isUnit
    exact ⟨hk,project_injective ((project_normalize u hk).trans he)⟩
  · rintro ⟨hk,rfl⟩
    exact (project_normalize u hk).symm

end Idyll
end Applications.Matroid.PluckerBand
