import Applications.Matroid.GroundIso
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Lifts of flat isomorphisms to labelled ground bijections -/

set_option autoImplicit false
set_option warningAsError true
open Set

namespace Applications.Matroid.Flat
variable {α β : Type*} {M : _root_.Matroid α} {N : _root_.Matroid β}

/-- The least flat containing the label. The bottom fibre consists of loops. -/
def supportFlat (M : _root_.Matroid α) (x : M.E) : Flat M := span M {x.val}

abbrev Fibre (M : _root_.Matroid α) (F : Flat M) := {x : M.E // supportFlat M x = F}

theorem supportFlat_le (x : M.E) (F : Flat M) :
    supportFlat M x ≤ F ↔ x.val ∈ carrier M F := span_singleton_le_iff M x.property F

theorem supportFlat_eq_bot (x : M.E) : supportFlat M x = ⊥ ↔ M.IsLoop x := by
  rw [← le_bot_iff, supportFlat_le, carrier_bot]
  rfl

theorem supportFlat_atom (x : M.E) (h : supportFlat M x ≠ ⊥) : IsAtom (supportFlat M x) :=
  (parallelClass M ⟨x.val, mt (supportFlat_eq_bot x).mpr h, x.property⟩).property

variable (f : Flat M ≃o Flat N)

/-- An isomorphism inducing the specified order map. -/
abbrev Lift := {g : GroundIso M N // g.flats = f}

theorem supportFlat_map (g : GroundIso M N) (x : M.E) :
    g.flats (supportFlat M x) = supportFlat N (g.equiv x) := by
  apply eq_of_forall_ge_iff
  intro G
  obtain ⟨F, rfl⟩ := g.flats.surjective G
  rw [OrderIso.le_iff_le, supportFlat_le, supportFlat_le, g.mem_flats]

variable (e : M.E ≃ N.E) (h : ∀ x, supportFlat N (e x) = f (supportFlat M x))
include h in
theorem incidence (x : M.E) (F : Flat M) :
    (e x).val ∈ carrier N (f F) ↔ x.val ∈ carrier M F := by
  rw [← supportFlat_le, ← supportFlat_le, h, OrderIso.le_iff_le]

include h in
theorem transport_span (X : Set M.E) :
    f (span M (Subtype.val '' X)) = span N (Subtype.val '' (e '' X)) := by
  apply eq_of_forall_ge_iff
  intro G
  obtain ⟨F, rfl⟩ := f.surjective G
  rw [OrderIso.le_iff_le, span_le_iff, span_le_iff]
  simp only [inter_eq_self_of_subset_left (show Subtype.val '' X ⊆ M.E from
    by rintro _ ⟨x, _, rfl⟩; exact x.property),
    inter_eq_self_of_subset_left (show Subtype.val '' (e '' X) ⊆ N.E from
    by rintro _ ⟨x, _, rfl⟩; exact x.property),
    subset_def, forall_mem_image]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ (incidence f e h x F).symm

include h in
theorem relabel_onGround : (onGround M).mapEquiv e = onGround N := by
  apply _root_.Matroid.ext_closure
  intro Y
  rw [← e.image_symm_image Y, relabel_closure]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← mem_preimage, preimage_image_eq _ e.injective]
  have w := incidence f e h x (span M (Subtype.val '' (e.symm '' Y)))
  rw [transport_span f e h] at w
  simpa only [Equiv.image_symm_image, onGround, _root_.Matroid.comap_closure_eq,
    mem_preimage, carrier_span] using w.symm

def liftOfSupport (h : ∀ x, supportFlat N (e x) = f (supportFlat M x)) : Lift f := by
  let g : GroundIso M N := {
    equiv := e
    indep := by
      intro X
      have hi := relabel_indep (onGround M) e X
      rw [relabel_onGround f e h] at hi
      simpa only [onGround, _root_.Matroid.comap_indep_iff, Subtype.val_injective.injOn,
        and_true] using hi }
  refine ⟨g, OrderIso.ext ?_⟩
  funext F
  apply GroundIso.flat_ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (g.mem_flats F x).trans (incidence f e h x F).symm

/-- All fibres except bottom and atoms are empty. -/
abbrev FibreMaps := ∀ F : Flat M, Fibre M F ≃ Fibre N (f F)

def assemble (p : FibreMaps f) : M.E ≃ N.E :=
  (Equiv.sigmaFiberEquiv (supportFlat M)).symm.trans
    ((Equiv.sigmaCongr f.toEquiv p).trans (Equiv.sigmaFiberEquiv (supportFlat N)))

theorem assemble_apply (p : FibreMaps f) (x : M.E) :
    assemble f p x = (p (supportFlat M x) ⟨x, rfl⟩).val := rfl

def lift (p : FibreMaps f) : Lift f :=
  liftOfSupport f (assemble f p) (fun x ↦ (p _ ⟨x, rfl⟩).property)

theorem lift_support (g : Lift f) (x : M.E) :
    supportFlat N (g.val.equiv x) = f (supportFlat M x) := by
  rw [← supportFlat_map, g.property]

def restrictLift (g : Lift f) : FibreMaps f := fun F ↦
  g.val.equiv.subtypeEquiv (fun x ↦ by
    change supportFlat M x = F ↔ supportFlat N (g.val.equiv x) = f F
    rw [lift_support, f.injective.eq_iff])

/-- Classify all lifts, without finiteness or a choice of representatives. -/
def liftEquiv : Lift f ≃ FibreMaps f where
  toFun := restrictLift f
  invFun := lift f
  left_inv _ := Subtype.ext (GroundIso.ext fun _ ↦ rfl)
  right_inv p := by
    funext F
    apply Equiv.ext
    rintro ⟨x, hx⟩
    subst F
    rfl

/-- Any flat other than bottom or an atom has no singleton generators. -/
theorem fibre_empty (F : Flat M) (h : F ≠ ⊥) (ha : ¬ IsAtom F) : IsEmpty (Fibre M F) := by
  constructor
  rintro ⟨x, rfl⟩
  exact ha (supportFlat_atom x h)

abbrev MultiplicityMaps :=
  (Fibre M ⊥ ≃ Fibre N (f ⊥)) ×
    (∀ a : Geometric.Atom (Flat M), Fibre M a.val ≃ Fibre N (f a.val))

/-- Give only the loop bijection and the nonloop bijection over each atom. -/
noncomputable def multiplicityEquiv : FibreMaps f ≃ MultiplicityMaps f := by
  classical
  let r : FibreMaps f → MultiplicityMaps f := fun p ↦ ⟨p ⊥, fun a ↦ p a.val⟩
  apply Equiv.ofBijective r
  constructor
  · intro p q he
    funext F
    by_cases h : F = ⊥
    · subst F
      exact congrArg Prod.fst he
    by_cases ha : IsAtom F
    · exact congrArg (fun z : MultiplicityMaps f ↦ z.2 ⟨F, ha⟩) he
    have := fibre_empty F h ha
    exact Subsingleton.elim _ _
  · intro z
    have empty (F : Flat M) (h : F ≠ ⊥) (ha : ¬ IsAtom F) : Fibre M F ≃ Fibre N (f F) := by
      haveI := fibre_empty F h ha
      haveI := fibre_empty (f F) (fun he ↦ h (f.injective (he.trans f.map_bot.symm)))
        (mt (f.isAtom_iff F).mp ha)
      exact Equiv.equivOfIsEmpty _ _
    refine ⟨fun F ↦ if h : F = ⊥ then h.symm ▸ z.1 else
      if ha : IsAtom F then z.2 ⟨F, ha⟩ else empty F h ha, ?_⟩
    apply Prod.ext
    · simp [r]
    · funext a
      simp [r, a.property.ne_bot, a.property]

/-- The order map determines which fibres must be compared, even for infinite grounds. -/
noncomputable def liftsByMultiplicity : Lift f ≃ MultiplicityMaps f :=
  (liftEquiv f).trans (multiplicityEquiv f)

theorem lift_iff_card [M.Finite] [N.Finite] :
    Nonempty (Lift f) ↔ Nat.card (Fibre M ⊥) = Nat.card (Fibre N ⊥) ∧
      ∀ a : Geometric.Atom (Flat M), Nat.card (Fibre M a.val) = Nat.card (Fibre N (f a.val)) := by
  rw [(liftsByMultiplicity f).nonempty_congr]
  unfold MultiplicityMaps
  rw [f.map_bot]
  constructor
  · rintro ⟨p, q⟩
    exact ⟨Nat.card_congr p, fun a ↦ Nat.card_congr (q a)⟩
  · rintro ⟨h, ha⟩
    exact ⟨(Finite.card_eq.mp h).some, fun a ↦ (Finite.card_eq.mp (ha a)).some⟩

/-- The automorphisms acting trivially on flats. -/
abbrev Kernel (M : _root_.Matroid α) := Lift (OrderIso.refl (Flat M))

noncomputable def kernelEquiv (M : _root_.Matroid α) :
    Kernel M ≃ Equiv.Perm (Fibre M ⊥) ×
      (∀ a : Geometric.Atom (Flat M), Equiv.Perm (Fibre M a.val)) :=
  liftsByMultiplicity _

def kernelTrans (g k : Kernel M) : Kernel M :=
  ⟨g.val.trans k.val, by rw [GroundIso.flats_trans, g.property, k.property]; rfl⟩

theorem kernelEquiv_trans (g k : Kernel M) :
    kernelEquiv M (kernelTrans g k) =
      ((kernelEquiv M g).1.trans (kernelEquiv M k).1,
        fun a ↦ ((kernelEquiv M g).2 a).trans ((kernelEquiv M k).2 a)) := by
  apply Prod.ext
  · exact Equiv.ext fun _ ↦ rfl
  · funext a
    exact Equiv.ext fun _ ↦ rfl

/-- Duplicating labels along a map covering the ground preserves the order of flats. -/
def comapFlats (M : _root_.Matroid α) (p : β → α) (hp : M.E ⊆ range p) :
    Flat M ≃o Flat (M.comap p) := by
  have hi (F : Flat M) : p '' (p ⁻¹' carrier M F) = carrier M F := by
    rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left ((carrier_subset M F).trans hp)]
  refine {
    toFun := fun F ↦ ofIsFlat _ (p ⁻¹' carrier M F) (by
      rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.comap_closure_eq, hi,
        (carrier_isFlat M F).closure])
    invFun := fun G ↦ span M (p '' carrier _ G)
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · intro F
    apply ext
    rw [carrier_span, carrier_ofIsFlat, hi, (carrier_isFlat M F).closure]
  · intro G
    apply ext
    rw [carrier_ofIsFlat, carrier_span, ← _root_.Matroid.comap_closure_eq,
      (carrier_isFlat _ G).closure]
  · intro F G
    change p ⁻¹' carrier M F ⊆ p ⁻¹' carrier M G ↔ carrier M F ⊆ carrier M G
    refine ⟨fun h ↦ ?_, preimage_mono⟩
    simpa only [hi] using image_mono (f := p) h

theorem comapFlats_support (M : _root_.Matroid α) (p : β → α) (hp : M.E ⊆ range p)
    (x : (M.comap p).E) :
    comapFlats M p hp (supportFlat M ⟨p x.val, x.property⟩) =
      supportFlat (M.comap p) x := by
  apply ext
  change p ⁻¹' M.closure {p x.val} = (M.comap p).closure {x.val}
  rw [_root_.Matroid.comap_closure_eq, image_singleton]

theorem supportFlat_simple [IsSimple M] (x : M.E) : supportFlat M x = point M x :=
  ext M (IsSimple.closure_singleton x.val x.property)

theorem unique_lift [IsSimple N] : Subsingleton (Lift f) := by
  constructor
  intro g k
  apply Subtype.ext
  apply GroundIso.ext
  intro x
  have he := (lift_support f g x).trans (lift_support f k x).symm
  rw [supportFlat_simple, supportFlat_simple] at he
  exact Subtype.ext (singleton_injective (congrArg (carrier N) he))

def bottomFibre (M : _root_.Matroid α) : Fibre M ⊥ ≃ M.loops where
  toFun x := ⟨x.val.val, (supportFlat_eq_bot x.val).mp x.property⟩
  invFun x := ⟨⟨x.val, M.closure_subset_ground _ x.property⟩,
    (supportFlat_eq_bot _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An atom's multiplicity counts only its nonloop labels. -/
def atomFibre (a : Geometric.Atom (Flat M)) :
    Fibre M a.val ≃ {x // parallelClass M x = a} where
  toFun x := ⟨⟨x.val.val, fun h ↦ a.property.ne_bot
    (x.property.symm.trans ((supportFlat_eq_bot _).mpr h)), x.val.property⟩, Subtype.ext x.property⟩
  invFun x := ⟨⟨x.val.val, x.val.property.mem_ground⟩, congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For simple matroids every order isomorphism lifts uniquely, even without
a finiteness assumption on either ground. -/
noncomputable def simpleLift [IsSimple M] [IsSimple N] : Lift f :=
  liftOfSupport f ((groundEquivAtoms M).trans
    ((Geometric.atomEquiv f).trans (groundEquivAtoms N).symm)) (by
      intro x
      rw [supportFlat_simple, supportFlat_simple]
      exact congrArg Subtype.val ((groundEquivAtoms N).apply_symm_apply
        (Geometric.atomEquiv f (groundEquivAtoms M x))))

end Applications.Matroid.Flat
