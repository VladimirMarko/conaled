import Examples.NativeBitCompare

/-! Build exact old proofs without traversing a new derivation or requiring
an old image of its intermediate terms. -/
namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics
open Request (matchesIndex matches_iff)

variable {V : Type} {G : Scope V}

def Payload.join (p q : Payload G) (z : Target G) (l : p.key.nf = z.index.nf)
    (r : q.key.nf = z.index.nf) (o : p.origin = q.origin) :
    Old (termEq G.ctx p.raw q.raw (B z.raw)) := by
  have left := convertLaw p.law (p.cast z l)
  have right := convertLaw q.law (q.cast z r)
  rw [l, o] at left
  rw [r] at right
  exact chain left (reverse right)

inductive Query (G : Scope V) where
  | member (p : Payload G) (z : Target G)
  | same (p q : Payload G) (z : Target G)

namespace Query

def claim : Query G → Judgment projectionSignature
  | .member p z => term G.ctx p.raw (B z.raw)
  | .same p q z => termEq G.ctx p.raw q.raw (B z.raw)

variable [DecidableEq V]

def check : Query G → Bool
  | .member p z => matchesIndex p.key z.index
  | .same p q z =>
    matchesIndex p.key z.index && matchesIndex q.key z.index && decide (p.origin = q.origin)

theorem necessary (r : Query G) (h : After r.claim) : r.check = true := by
  cases r with
  | member p z =>
    exact (matches_iff _ _).mpr (p.index_eq z _ (source_holds (G := G) h (fun _ => false)))
  | same p q z =>
    obtain ⟨l,r,o⟩ := p.related q z h
    simp only [check, Bool.and_eq_true, matches_iff, decide_eq_true_eq]
    exact ⟨⟨l,r⟩,o⟩

def certify (r : Query G) (h : r.check = true) : Old r.claim := by
  cases r with
  | member p z => exact convertTerm p.typed (p.cast z ((matches_iff _ _).mp h))
  | same p q z =>
    simp only [check, Bool.and_eq_true, matches_iff, decide_eq_true_eq] at h
    exact p.join q z h.1.1 h.1.2 h.2

def recover (r : Query G) (d : After r.claim) : Old r.claim := r.certify (r.necessary d)

theorem exact_check (r : Query G) : r.check = true ↔ Nonempty (Old r.claim) :=
  ⟨fun h => ⟨r.certify h⟩, fun ⟨p⟩ => r.necessary (retain source p)⟩

theorem iff (r : Query G) : Nonempty (After r.claim) ↔ Nonempty (Old r.claim) :=
  ⟨Nonempty.map r.recover, Nonempty.map (retain source)⟩

end Query
end SquareKit.NativeBit.Reflection.OpenInput
