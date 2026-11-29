import SquareKit.SheafGroupoidOriginalSiteMorphisms
import Examples.ArrowSheafification

/-! Original-site bundle descent on the two-point site, including genuinely joint
and empty covering families. The actual restricted unit retains nontrivial isotropy. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.SheafGroupoidOriginalSite
open CategoryTheory Opposite TopologicalSpace SquareKit
open Examples.ArrowSheafification
open SquareKit.ArrowSheafification
open SquareKit.SheafGroupoid

abbrev J := LocallyConstantSheaf.site X
abbrev operations := Completion.operations X G

/-- Local generation is available for every bundle, without a chosen global point. -/
example (U : Opens X) (P : Bundle.Principal operations ((sectionParameter J).obj U)) :
    OriginalSite.localPresentationSieve operations P ∈ J U :=
  OriginalSite.localPresentationSieve_mem operations P

def jointCover (b : Bool) : singleton b ⟶ (⊤ : Opens X) := homOfLE le_top

theorem joint_covering : Sieve.ofArrows singleton jointCover ∈ J ⊤ := by
  intro b hb
  exact ⟨singleton b, jointCover b, Sieve.ofArrows_mk _ _ b, rfl⟩

/-- Presentations can refine a genuinely joint original-site cover. -/
theorem joint_local_presentations
    (P : Bundle.Principal operations ((sectionParameter J).obj ⊤)) :
    OriginalSite.localPresentationSieve operations P ⊓
      Sieve.ofArrows singleton jointCover ∈ J ⊤ :=
  J.intersection_covering (OriginalSite.localPresentationSieve_mem operations P)
    joint_covering

theorem singleton_ne_top (b : Bool) : singleton b ≠ ⊤ := by
  intro h
  have hn : (!b) ∈ singleton b := h ▸ trivial
  cases b <;> cases hn

/-- Empty refinements remain covering at the empty open. No local object is selected. -/
theorem empty_local_presentations
    (P : Bundle.Principal operations ((sectionParameter J).obj ⊥)) :
    OriginalSite.localPresentationSieve operations P ⊓ (⊥ : Sieve (⊥ : Opens X)) ∈ J ⊥ := by
  apply J.intersection_covering (OriginalSite.localPresentationSieve_mem operations P)
  intro x hx
  exact hx.elim

/-- The same actual unit retains the two different automorphisms at the top open. -/
theorem restricted_unit_distinct :
    ((OriginalSite.unit operations).app (.mk (op ⊤))).toFunctor.map
        (Completion.loop X G (op ⊤) (LocallyConstant.const (⊤ : Opens X) flip)) ≠
      ((OriginalSite.unit operations).app (.mk (op ⊤))).toFunctor.map
        (Completion.loop X G (op ⊤) (LocallyConstant.const (⊤ : Opens X) (1 : G))) := by
  intro h
  have he := (OriginalSite.unitFullyFaithful operations ⊤).map_injective h
  have hl := (Completion.loopEquiv X G (op ⊤)).injective he
  exact flip_ne_one (congrArg (fun s : LocallyConstant (⊤ : Opens X) G =>
    s ⟨false, trivial⟩) hl)

/-- The original two-member cover gives an equivalence of native descent categories. -/
theorem joint_descent_equivalence :
    ((OriginalSite.pseudofunctor operations).toDescentData jointCover).IsEquivalence := by
  let := OriginalSite.isStack operations
  exact (OriginalSite.pseudofunctor operations).isEquivalence_toDescentData (J := J) jointCover joint_covering

/-- Every compatible joint-cover bundle datum is recovered by an actual global bundle. -/
theorem joint_effective (D : (OriginalSite.pseudofunctor operations).DescentData jointCover) :
    ∃ P : Bundle.Principal operations ((sectionParameter J).obj ⊤),
      Nonempty (((OriginalSite.pseudofunctor operations).toDescentData jointCover).obj P ≅ D) := by
  let := joint_descent_equivalence
  exact Functor.EssSurj.mem_essImage _ D

def emptyCover (i : Empty) : (⊥ : Opens X) ⟶ (⊥ : Opens X) := nomatch i

theorem empty_covering : Sieve.ofArrows (fun _ : Empty => (⊥ : Opens X)) emptyCover ∈ J ⊥ := by
  intro x hx
  exact hx.elim

/-- The native empty-family descent functor is an equivalence, without an inhabitant. -/
theorem empty_descent_equivalence :
    ((OriginalSite.pseudofunctor operations).toDescentData emptyCover).IsEquivalence := by
  let := OriginalSite.isStack operations
  exact (OriginalSite.pseudofunctor operations).isEquivalence_toDescentData (J := J) emptyCover empty_covering

/-- Empty descent data are effective at the empty open. -/
theorem empty_effective (D : (OriginalSite.pseudofunctor operations).DescentData emptyCover) :
    ∃ P : Bundle.Principal operations ((sectionParameter J).obj ⊥),
      Nonempty (((OriginalSite.pseudofunctor operations).toDescentData emptyCover).obj P ≅ D) := by
  let := empty_descent_equivalence
  exact Functor.EssSurj.mem_essImage _ D

end Examples.SheafGroupoidOriginalSite
