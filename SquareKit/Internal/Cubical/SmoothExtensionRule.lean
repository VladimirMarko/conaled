import SquareKit.Internal.Cubical.SmoothGenericBox
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! A single extension over the space of branches. Base change the
lifting problem along the filled branch projection before extending
evaluation. Repeat over the space of motives to vary both inputs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree
universe u
variable {A B W T U : Ordinary.{u}} (i : A ⟶ B) (p : B ⟶ W)
    (P : B ⟶ U) (q : T ⟶ U)

abbrev branches := display (i ≫ p) (i ≫ P) q
abbrev restrictions (r : T ⟶ W) (i : A ⟶ B) (p : B ⟶ W) :=
  pullback.lift (pullback.fst r (i ≫ p)) (pullback.snd r (i ≫ p) ≫ i)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

variable {X : Ordinary.{u}} (r : X ⟶ W)
theorem restrictions_square :
    IsPullback (restrictions r i p) (pullback.snd r (i ≫ p)) (pullback.snd r p) i :=
  IsPullback.of_right (by
    rw [show restrictions r i p ≫ pullback.fst r p = pullback.fst r (i ≫ p) from pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback r (i ≫ p)) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback r p)

abbrev branchObject := space (i ≫ p) (i ≫ P) q

structure ExtensionRule where
  sectionMap : branchObject i p P q ⟶ space p P q
  computes : restrictions (branches i p P q) i p ≫
    (read p P q _ sectionMap).val = evaluation (i ≫ p) (i ≫ P) q

variable {i p q} (h : LocalLifting i) (Q : LocalOperations q)
    {G : Composition (i ≫ p)} (hg : G.Lawful)
include Q h hg in
theorem extension_rule : Nonempty (ExtensionRule i p P q) := by
  let s := branches i p P q
  let e := IsPullback.of_hasPullback s p
  let a := restrictions s i p
  have j : LocalLifting a := h.base_change (restrictions_square i p s)
    (Composition.pull_lawful (Q.product (i ≫ P) hg).lawful e)
  have w : evaluation (i ≫ p) (i ≫ P) q ≫ q = a ≫ pullback.snd s p ≫ P := by
    rw [evaluation_over, ← Category.assoc a, show a ≫ pullback.snd s p = _ from (restrictions_square i p s).w,
      Category.assoc]
  obtain ⟨f, l, g⟩ := j.lift Q.patch Q.lawful _ _ w
  refine ⟨⟨(read p P q _).symm ⟨f,g⟩, ?_⟩⟩
  rw [Equiv.apply_symm_apply]
  exact l

variable {P} {S T' : Over W} (R : ExtensionRule i p P q)
    (f : S ⟶ branchObject i p P q)

theorem restrict_pre (m : S ⟶ T') :
    restrictions S.hom i p ≫ ((Over.pullback p).map m).left =
    ((Over.pullback (i ≫ p)).map m).left ≫ restrictions T'.hom i p := by
  apply pullback.hom_ext <;> simp [restrictions, Over.pullback]

theorem ExtensionRule.beta :
    restrictions S.hom i p ≫ (read p P q _ (f ≫ R.sectionMap)).val =
      (read (i ≫ p) (i ≫ P) q S f).val := by
  rw [read_pre, ← Category.assoc, restrict_pre, Category.assoc, R.computes]
  exact (read_pre (𝟙 _) f).symm.trans (by rw [Category.comp_id])

abbrev motives (p : B ⟶ W) (U : Ordinary.{u}) := display p (toUnit _) (toUnit U)
abbrev motive (p : B ⟶ W) (U : Ordinary.{u}) := evaluation p (toUnit _) (toUnit U)
/-- Keep the motive and branch spaces behind one projection at specialization sites. -/
structure Universal (i : A ⟶ B) (p : B ⟶ W) (q : T ⟶ U) where
  extension : ExtensionRule (restrictions (motives p U) i p) (pullback.fst (motives p U) p) (motive p U) q

variable (L : LocalOperations (toUnit U)) {F : Composition p} (hp : F.Lawful)
include L Q h hg hp in
theorem universal : Nonempty (Universal i p q) := by
  let d := motives p U
  have hd := (L.product (toUnit _) hp).lawful
  have j : LocalLifting (restrictions d i p) :=
    h.base_change (restrictions_square i p d)
      (Composition.pull_lawful hd (IsPullback.of_hasPullback d p))
  have e : restrictions d i p ≫ pullback.fst d p = pullback.fst d (i ≫ p) :=
    pullback.lift_fst _ _ _
  have k := Composition.pull_lawful hg (IsPullback.of_hasPullback d (i ≫ p)).flip
  obtain ⟨g, hg'⟩ : ∃ g : Composition (restrictions d i p ≫ pullback.fst d p), g.Lawful := by
    rw [e]
    exact ⟨_, k⟩
  obtain ⟨R⟩ := extension_rule (motive p U) j Q hg'
  exact ⟨⟨R⟩⟩

end SquareKit.Cubical.SmoothModes.SectionSpace
