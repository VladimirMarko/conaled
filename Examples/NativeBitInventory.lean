import Examples.NativeBitImages

/-! Determine exactly which words and payload origins have source witnesses. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed.Images
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open OpenInput (two)
variable {V W : Type} {G : Frame V} {H : Frame W} (u : Images G H)

/-- Only payload names have a source fiber. -/
def fiber (i : V) : Option (IndexTerm V) :=
  match u.entry i with
  | .root .. => none
  | .payload p _ _ _ _ => some p.key.nf

theorem root_iff (i : V) : u.fiber i = none ↔ Root G i := by
  unfold fiber
  cases u.entry i with
  | root x r n y e =>
    have h := rooted x
    rw [n] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | payload p r o q e =>
    have := origin_payload p o
    exact ⟨nofun, fun h => by unfold Root at h; omega⟩

include u in
theorem realizes (w : IndexTerm V) (h : Root G w.base) :
    ∃ x : Key G, x.nf = w := by
  induction w with
  | var i =>
    have k := (u.root_iff i).mpr h
    unfold fiber at k
    revert k
    cases u.entry i with
    | root x r n y e => intro; exact ⟨x,n⟩
    | payload => nofun
  | successor w ih =>
    obtain ⟨x,e⟩ := ih h
    exact ⟨x.step, congrArg IndexTerm.successor e⟩
  | double w ih =>
    obtain ⟨x,e⟩ := ih h
    exact ⟨x.double, congrArg IndexTerm.double e⟩

theorem payload_at {i : V} {w : IndexTerm V} (h : u.fiber i = some w) :
    ∃ p : Item G, p.origin = some i ∧ p.key.nf = w := by
  unfold fiber at h
  revert h
  cases u.entry i with
  | root => nofun
  | payload p r o q e => intro h; exact ⟨p,o,Option.some.inj h⟩

theorem origin_at [DecidableEq V] (p : Item G) {i : V} (h : p.origin = some i) :
    u.fiber i = some p.key.nf := by
  unfold fiber
  cases u.entry i with
  | root x r n y e =>
    have k := rooted x
    rw [n] at k
    change num (G.env on i) = 1 at k
    have := origin_payload p h
    omega
  | payload q r o y e =>
    apply congrArg some
    apply q.necessary
    intro f
    have sem := prior_valid two (fun _ h => h.elim) p.law _ (G.fits f)
    rw [r, ← show normal p.key.nf p.origin = .var i by rw [h]; rfl]
    exact sem.2 ▸ sem.1

end SquareKit.NativeBit.Reflection.Telescope.Computed.Images
