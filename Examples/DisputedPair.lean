import Examples.ExplanationTree

/-! Classify a disputed pair before checking the requested upper bound
and coverage of each projection. A label step alone supplies no program. -/
namespace SquareKit.FiniteTheory.Translation.Completion
open FiniteGeneration FirstOrderCompiler

inductive Claim
  | program (tree : Raw) (term : String)
  | corner (tree : Raw)
  | excluded

structure Dispute where
  σ : Vocabulary
  n : Nat
  m : Nat
  l : Destination σ n
  r : Destination σ m
  kind : Presentation
  seeds : Finset (Cell n m)
  allowed : Finset (Cell n m)
  pair : Cell n m

namespace Dispute
variable (d : Dispute)

def ordinary := forced d.l d.r d.seeds
def minimum := propose d.l d.r d.seeds d.kind

theorem subset : d.ordinary ⊆ d.minimum := by
  unfold minimum propose
  cases d.kind with
  | arbitrary => exact Finset.Subset.refl _
  | byLabels =>
    exact fun _ h => (least_forced d.l d.r d.seeds _ (labeled_compatible d.l d.r d.seeds)).mpr
      (fun _ e => subset_generate _ _ e) h

def check : Claim → Bool
  | .program p text =>
    match decodeSource d.σ d.seeds p with
    | some a => decide (a.fold (applyBoth d.l d.r) Subtype.val = d.pair ∧
                         display (sourceOf a) = text)
    | none => false
  | .corner p =>
    match d.kind,decodeLabels d.σ d.seeds p with
    | .byLabels,some a => decide (a.fold (extended d.l d.r) Subtype.val = d.pair ∧
                                   d.pair ∉ d.ordinary)
    | _,_ => false
  | .excluded => decide (d.pair ∉ d.minimum)

def States : Claim → Prop
  | .program p text =>
    ∃ a, decodeSource d.σ d.seeds p = some a ∧ display (sourceOf a) = text ∧
      a.fold (applyBoth d.l d.r) Subtype.val = d.pair ∧ Delivers d.l d.r d.seeds d.pair ∧
      d.pair ∈ d.minimum
  | .corner p =>
    (∃ a, decodeLabels d.σ d.seeds p = some a ∧
      a.fold (extended d.l d.r) Subtype.val = d.pair) ∧
      d.kind = .byLabels ∧ ¬Delivers d.l d.r d.seeds d.pair ∧ d.pair ∈ d.minimum
  | .excluded => d.pair ∉ d.minimum ∧ ¬Delivers d.l d.r d.seeds d.pair

theorem sound (c : Claim) (h : d.check c = true) : d.States c := by
  cases c <;> simp only [check,States] at *
  · split at h
    next a e =>
      obtain ⟨t,f⟩ := of_decide_eq_true h
      have m := forced_by _ _ _ _ a t
      exact ⟨a,e,f,t,(forced_iff ..).mp m,d.subset m⟩
    contradiction
  · split at h
    next a k e =>
      obtain ⟨t,f⟩ := of_decide_eq_true h
      refine ⟨⟨a,e,t⟩,k,fun u => f ((forced_iff ..).mpr u),?_⟩
      rw [minimum,k]
      exact (mem_iff ..).mpr ⟨a,t⟩
    contradiction
  · have e := of_decide_eq_true h
    exact ⟨e,fun u => e (d.subset ((forced_iff ..).mpr u))⟩

def discover (cache : Bool) : Claim :=
  if h : d.pair ∈ d.ordinary then
    let a := explain (enumerateLetters d.σ) (enumerateCells d.n d.m)
      (applyBoth d.l d.r) d.seeds cache ⟨d.pair,h⟩
    .program (eraseSource a.val) (display (sourceOf a.val))
  else match d.kind with
  | .arbitrary => .excluded
  | .byLabels =>
    if e : d.pair ∈ labeled d.l d.r d.seeds then
      let a := explain (enumerateExtended d.σ) (enumerateCells d.n d.m)
        (extended d.l d.r) d.seeds cache ⟨d.pair,e⟩
      .corner (eraseLabels a.val)
    else .excluded

theorem complete (cache : Bool) : d.check (d.discover cache) = true := by
  unfold discover
  split
  · rename_i pos
    let a := explain (enumerateLetters d.σ) (enumerateCells d.n d.m)
      (applyBoth d.l d.r) d.seeds cache ⟨d.pair,pos⟩
    simp only [check,decode_source,decide_eq_true_eq]
    exact ⟨a.property,trivial⟩
  · rename_i h
    cases e : d.kind with
    | arbitrary => exact decide_eq_true (by rwa [minimum,e])
    | byLabels =>
      dsimp only
      split
      · rename_i yes
        let a := explain (enumerateExtended d.σ) (enumerateCells d.n d.m)
          (extended d.l d.r) d.seeds cache ⟨d.pair,yes⟩
        simp only [check,e,decode_labels,decide_eq_true_eq]
        exact ⟨a.property,h⟩
      · rename_i k
        exact decide_eq_true (by rwa [minimum,e])

end Dispute

structure Finding where
  claim : Claim
  fits : Bool
  left : Bool
  right : Bool

namespace Dispute
variable (d : Dispute)

def assess (c : Claim) : Finding :=
  ⟨c,decide (d.minimum ⊆ d.allowed),
    decide (∀ x, ∃ y, (x,y) ∈ d.minimum),
    decide (∀ y, ∃ x, (x,y) ∈ d.minimum)⟩

def verify (f : Finding) : Bool :=
  let p := d.assess f.claim
  d.check f.claim && p.fits == f.fits && p.left == f.left && p.right == f.right

def Meaning (f : Finding) : Prop :=
  d.States f.claim ∧
  (f.fits = true ↔ ∃ t : Set (Cell d.n d.m), Accepts d.l d.r d.kind t ∧
    (d.seeds : Set (Cell d.n d.m)) ⊆ t ∧ t ⊆ (d.allowed : Set (Cell d.n d.m))) ∧
  (f.left = true ↔ ∀ x, ∃ y, (x,y) ∈ d.minimum) ∧
  (f.right = true ↔ ∀ y, ∃ x, (x,y) ∈ d.minimum)

theorem verified (f : Finding) (h : d.verify f) : d.Meaning f := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := h
  rw [Meaning,← b,← c,← e]
  simp only [assess,decide_eq_true_eq]
  exact ⟨d.sound _ a, feasible ..,trivial,trivial⟩

theorem verified_discover (cache : Bool) : d.verify (d.assess (d.discover cache)) = true := by
  simp [verify,assess,complete]

end Dispute
end SquareKit.FiniteTheory.Translation.Completion
