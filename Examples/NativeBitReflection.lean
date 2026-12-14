import Examples.NativeBitNormalForms

/-! Use the sound tagged model to read constraints from arbitrary
extended derivations, then build proofs using only the old theory. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics

theorem read_B (u : RawIndex) : read (B u) = tagged.fiber (read u) :=
  eval_B tagged _ _

theorem read_t (u : RawIndex) : read (t u) = val (.number (tagged.next (num (read u)))) :=
  eval_t tagged _ _

theorem agrees (x y : Index) (e : read x.raw = read y.raw) : x.nf = y.nf := by
  rw [x.denote, y.denote] at e
  exact separates (congrArg num e)

theorem singleton (k v : Nat) :
    Has (val (.number v)) (tagged.fiber (val (.number k))) ↔ v = k :=
  ⟨fun h => h.2, fun e => ⟨rfl, e⟩⟩

theorem types_eq (x y : Index) (h : After (typeEq Γ (B x.raw) (B y.raw))) :
    x.nf = y.nf := by
  have e := (interpreted h).2
  change read (B x.raw) = read (B y.raw) at e
  rw [read_B, read_B, x.denote, y.denote] at e
  have p := (singleton (code x.nf) (code x.nf)).mpr rfl
  rw [e] at p
  exact separates ((singleton _ _).mp p)

namespace Payload
variable {x y : Index} (p : Payload x) (q : Payload y) (z : Index)

theorem denote : read p.raw = val (.number (code x.step.nf)) := by
  have h : read p.raw = read (t x.nf.expression) := (old p.law).2
  rw [h, read_t, reads]
  rfl

theorem index_eq (h : Has (read p.raw) (read (B z.raw))) : x.step.nf = z.nf := by
  rw [read_B, p.denote, z.denote] at h
  exact separates ((singleton _ _).mp h)

theorem related (h : After (termEq Γ p.raw q.raw (B z.raw))) :
    x.step.nf = z.nf ∧ y.step.nf = z.nf := by
  have hp : Has (read p.raw) (read (B z.raw)) := (interpreted h).1
  have e : read p.raw = read q.raw := (interpreted h).2
  have hq : Has (read q.raw) (read (B z.raw)) := e ▸ hp
  exact ⟨p.index_eq z hp, q.index_eq z hq⟩

def join (l : x.step.nf = z.nf) (r : y.step.nf = z.nf) :
    Old (termEq Γ p.raw q.raw (B z.raw)) := by
  have eq : x.nf = y.nf := IndexTerm.successor.inj (l.trans r.symm)
  have left := convertLaw p.law (overB (x.step.join z l))
  have right := convertLaw q.law (overB (y.step.join z r))
  rw [eq] at left
  exact chain left (reverse right)

end Payload
/-- Pack an arbitrary index successor with its chosen payload. Each layer
projects the previous payload from a fresh dependent pair. -/
def layers (x : Index) : Nat → Payload x
  | 0 => .chosen x
  | n + 1 => (layers x n).snd

inductive Input where
  | variable
  | step (e : Input)
  | double (e : Input)
  | projected (e : Input) (depth : Nat)

def Input.resolve : Input → Index
  | .variable => .word (.var m)
  | .step e => e.resolve.step
  | .double e => e.resolve.double
  | .projected e n => (layers e.resolve n).fst

inductive Request where
  | equal (x y : Input)
  | fibers (x y : Input)
  | member (x : Input) (n : Nat) (z : Input)
  | same (x : Input) (n : Nat) (y : Input) (k : Nat) (z : Input)

def Request.claim : Request → Judgment projectionSignature
  | .equal x y => termEq Γ x.resolve.raw y.resolve.raw N
  | .fibers x y => typeEq Γ (B x.resolve.raw) (B y.resolve.raw)
  | .member x n z => term Γ (layers x.resolve n).raw (B z.resolve.raw)
  | .same x n y k z => termEq Γ (layers x.resolve n).raw (layers y.resolve k).raw (B z.resolve.raw)

namespace Request

def matchesIndex (x y : Index) := decide (code x.nf = code y.nf)

theorem matches_iff (x y : Index) : matchesIndex x y = true ↔ x.nf = y.nf := by
  rw [matchesIndex, decide_eq_true_eq]
  exact ⟨fun h => separates h, congrArg code⟩

/-- Only compare numeric tags. Projection depth affects the proof tree,
but the two beta rules erase every such layer from its normal form. -/
def check : Request → Bool
  | .equal x y | .fibers x y => matchesIndex x.resolve y.resolve
  | .member x _ z => matchesIndex x.resolve.step z.resolve
  | .same x _ y _ z =>
    matchesIndex x.resolve.step z.resolve && matchesIndex y.resolve.step z.resolve

theorem necessary (r : Request) (h : After r.claim) : r.check = true := by
  cases r with
  | equal x y => exact (matches_iff _ _).mpr (agrees x.resolve y.resolve (interpreted h).2)
  | fibers x y => exact (matches_iff _ _).mpr (types_eq _ _ h)
  | member x n z =>
    exact (matches_iff _ _).mpr ((layers x.resolve n).index_eq z.resolve (interpreted h))
  | same x n y k z =>
    rw [check, Bool.and_eq_true, matches_iff, matches_iff]
    exact (layers x.resolve n).related (layers y.resolve k) z.resolve h

def certify (r : Request) (h : r.check = true) : Old r.claim := by
  cases r with
  | equal x y => exact x.resolve.join y.resolve ((matches_iff _ _).mp h)
  | fibers x y => exact overB (x.resolve.join y.resolve ((matches_iff _ _).mp h))
  | member x n z =>
    exact convertTerm (layers x.resolve n).typed
      (overB (x.resolve.step.join z.resolve ((matches_iff _ _).mp h)))
  | same x n y k z =>
    rw [check, Bool.and_eq_true, matches_iff, matches_iff] at h
    exact (layers x.resolve n).join (layers y.resolve k) z.resolve h.1 h.2

/-- The input proof can use every rule and arbitrary new intermediate terms.
The output is a derivation of the exact old judgment. -/
def recover (r : Request) (p : After r.claim) : Old r.claim :=
  r.certify (r.necessary p)

theorem exact_check (r : Request) : r.check = true ↔ Nonempty (Old r.claim) :=
  ⟨fun h => ⟨r.certify h⟩, fun ⟨p⟩ => r.necessary (retain source p)⟩

theorem iff (r : Request) : Nonempty (After r.claim) ↔ Nonempty (Old r.claim) :=
  ⟨Nonempty.map r.recover, Nonempty.map (retain source)⟩

end Request

example : (Request.member .variable 3 (.projected .variable 4)).check = true := rfl

example : (Request.same .variable 1 .variable 2 .variable).check = false := rfl

example : (Request.fibers (.step .variable) (.projected .variable 8)).check = true := rfl
end SquareKit.NativeBit.Reflection
