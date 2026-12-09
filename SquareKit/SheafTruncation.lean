import SquareKit.SheafPredicate

/-! Local truncation eliminates into arbitrary proposition displays. A display
is propositional when each of its section fibers has at most one inhabitant. -/
noncomputable section
namespace SquareKit.SheafTruncation
open CategoryTheory Opposite SheafPredicate
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B Γ : Sheaf J (Type w)}

def predicate (p : A ⟶ Γ) : Subfunctor Γ.obj := SheafImage.localImage ⊤ p

abbrev object (p : A ⟶ Γ) : Sheaf J (Type w) :=
  subtype (predicate p) (SheafImage.localImage_isSheaf _ _)

abbrev projection (p : A ⟶ Γ) : object p ⟶ Γ := inclusion _ _

instance projection_mono (p : A ⟶ Γ) : Mono (projection p) := inclusion_mono _ _

def intro (p : A ⟶ Γ) : A ⟶ object p :=
  lift _ _ p (fun U a => (⊤ : Subfunctor A.obj).image p.hom |>.le_sheafify J U ⟨a, trivial, rfl⟩)

@[simp] theorem intro_projection (p : A ⟶ Γ) : intro p ≫ projection p = p := rfl

theorem range_closed (m : B ⟶ Γ) (hm : ∀ U, Function.Injective (m.hom.app U)) :
    Closed (Subfunctor.range m.hom) := by
  let : ∀ U, Mono (m.hom.app U) := fun U => (mono_iff_injective _).mpr (hm U)
  let : Mono m.hom := NatTrans.mono_of_mono_app _
  exact Presieve.isSheaf_iso J (asIso (Subfunctor.toRange m.hom))
    ((isSheaf_iff_isSheaf_of_type _ _).mp B.property)

def rangeIso (m : B ⟶ Γ) (hm : ∀ U, Function.Injective (m.hom.app U)) :
    B ≅ subtype (Subfunctor.range m.hom) (range_closed m hm) := by
  let : ∀ U, Mono (m.hom.app U) := fun U => (mono_iff_injective _).mpr (hm U)
  let : Mono m.hom := NatTrans.mono_of_mono_app _
  exact ⟨⟨(asIso (Subfunctor.toRange m.hom)).hom⟩,
    ⟨(asIso (Subfunctor.toRange m.hom)).inv⟩,
    by ext : 1; exact (asIso (Subfunctor.toRange m.hom)).hom_inv_id,
    by ext : 1; exact (asIso (Subfunctor.toRange m.hom)).inv_hom_id⟩

theorem rangeIso_projection (m : B ⟶ Γ) (hm : ∀ U, Function.Injective (m.hom.app U)) :
    (rangeIso m hm).hom ≫ inclusion _ _ = m := by
  ext : 1
  exact Subfunctor.toRange_ι m.hom

/-- A branch over the witness display factors through its local truncation
when the target display is propositional. -/
def rec (p : A ⟶ Γ) (m : B ⟶ Γ) (hm : ∀ U, Function.Injective (m.hom.app U))
    (t : A ⟶ B) (ht : t ≫ m = p) : object p ⟶ B :=
  lift _ (range_closed m hm) (projection p) (by
    have h : predicate p ≤ Subfunctor.range m.hom := by
      apply (SheafImage.adjunction ⊤ p _ (range_closed m hm)).mpr
      intro U a _
      exact ⟨t.hom.app U a, congrArg (fun k => k.hom.app U a) ht⟩
    exact fun U a => h U a.property) ≫ (rangeIso m hm).inv

theorem rec_projection (p : A ⟶ Γ) (m : B ⟶ Γ)
    (hm : ∀ U, Function.Injective (m.hom.app U)) (t : A ⟶ B) (ht : t ≫ m = p) :
    rec p m hm t ht ≫ m = projection p := by
  have hi := congrArg (fun k => (rangeIso m hm).inv ≫ k) (rangeIso_projection m hm)
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hi
  unfold rec
  rw [Category.assoc, ← hi]
  rfl

theorem rec_beta (p : A ⟶ Γ) (m : B ⟶ Γ)
    (hm : ∀ U, Function.Injective (m.hom.app U)) (t : A ⟶ B) (ht : t ≫ m = p) :
    intro p ≫ rec p m hm t ht = t := by
  ext U a
  apply hm U
  have h := congrArg (fun k => k.hom.app U a)
    (show (intro p ≫ rec p m hm t ht) ≫ m = t ≫ m by
      rw [Category.assoc, rec_projection, intro_projection, ht])
  exact h

theorem rec_unique (p : A ⟶ Γ) (m : B ⟶ Γ)
    (hm : ∀ U, Function.Injective (m.hom.app U)) (t : A ⟶ B) (ht : t ≫ m = p)
    (s : object p ⟶ B) (hs : s ≫ m = projection p) : s = rec p m hm t ht := by
  ext U a
  apply hm U
  exact congrArg (fun k => k.hom.app U a) (hs.trans (rec_projection p m hm t ht).symm)

variable {A' Γ' : Sheaf J (Type w)}

theorem predicate_pullback {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g) : (predicate p).preimage g.hom = predicate p' :=
  SheafImage.beck_chevalley ⊤ sq

def comparison {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g) : object p' ⟶ object p :=
  lift _ _ (projection p' ≫ g) (fun U x => by
    exact Eq.mpr (congrArg (fun Q => Q.obj U x.val) (predicate_pullback sq)) x.property)

@[simp] theorem comparison_projection
    {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g) : comparison sq ≫ projection p = projection p' ≫ g := rfl

theorem comparison_pullback {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g) :
    IsPullback (comparison sq) (projection p') (projection p) g := by
  open Limits in
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rfl)
    (fun s => lift _ _ s.snd (fun U x => ?_)) ?_ ?_ ?_)
  · rw [← predicate_pullback sq]
    have h := congrArg (fun k => k.hom.app U x) s.condition
    change (s.fst.hom.app U x).val = g.hom.app U (s.snd.hom.app U x) at h
    change (predicate p).obj U (g.hom.app U (s.snd.hom.app U x))
    rw [← h]
    exact (s.fst.hom.app U x).property
  · intro s
    apply (cancel_mono (projection p)).mp
    exact s.condition.symm
  · intro s
    rfl
  · intro s l _ hr
    apply (cancel_mono (projection p')).mp
    exact hr

theorem intro_natural {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g) : intro p' ≫ comparison sq = a ≫ intro p := by
  apply (cancel_mono (projection p)).mp
  rw [Category.assoc, comparison_projection, ← Category.assoc, intro_projection,
    Category.assoc, intro_projection]
  exact sq.w.symm

theorem rec_natural {B' : Sheaf J (Type w)}
    {a : A' ⟶ A} {p' : A' ⟶ Γ'} {p : A ⟶ Γ} {g : Γ' ⟶ Γ}
    (sq : IsPullback a p' p g)
    (m : B ⟶ Γ) (hm : ∀ U, Function.Injective (m.hom.app U))
    (m' : B' ⟶ Γ') (hm' : ∀ U, Function.Injective (m'.hom.app U))
    (b : B' ⟶ B) (hb : b ≫ m = m' ≫ g)
    (t : A ⟶ B) (ht : t ≫ m = p) (t' : A' ⟶ B') (ht' : t' ≫ m' = p') :
    rec p' m' hm' t' ht' ≫ b = comparison sq ≫ rec p m hm t ht := by
  ext U x
  apply hm U
  have h : (rec p' m' hm' t' ht' ≫ b) ≫ m =
      (comparison sq ≫ rec p m hm t ht) ≫ m := by
    rw [Category.assoc, hb, ← Category.assoc, rec_projection,
      Category.assoc, rec_projection, comparison_projection]
  exact congrArg (fun k => k.hom.app U x) h

end SquareKit.SheafTruncation
