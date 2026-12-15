import Applications.Stack.Compact
import Examples.FirstOrderSupport

/-! Two independent prices of removing an unavailable call. -/
namespace FirstOrderCompiler.Support.Example
open FirstOrderRelations Representation Resources.FoldCompiler StackMachine

theorem stays (n : Nat) :
    output policy (original n) = ⟨full _,shared n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f : Piece SmallOp [.base] .base → Piece SmallOp [.base] .base := fun x =>
      let y := prune policy (Interpretation.translate (includeOp policy)
        (combine (Γ := [.base,.base]) (.var .here) (.var .here))) (((),full .base),x.mark)
      ⟨y.mark,.letE x.code y.code⟩
    exact congrArg f ih

theorem retained (n : Nat) :
    compact policy (withDead n) (admitted n) = .fst (.pair (shared n) .unit) := by
  have e : output policy (withDead n) = ⟨full _,.fst (.pair (shared n) .unit)⟩ := by
    let f : Piece SmallOp [.base] .base → Piece SmallOp [.base] .base :=
      fun x => ⟨x.mark,.fst (.pair x.code .unit)⟩
    exact congrArg f (stays n)
  unfold compact
  generalize_proofs h k
  revert h k
  rw [e]
  intro _ _
  rfl

def steps (t : T) := (compileCode t []).instructions

theorem small (n : Nat) : steps (shared n) = 1 + 17*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold steps compileCode at *
    rw [shared,instructions_letE,ih]
    change 1+17*n+7+10 = _
    omega

theorem big (n : Nat) : steps (tree n) + 8 = 9 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold steps compileCode at *
    erw [tree,combine,instructions_binary,pow_succ]
    omega

theorem overhead (n : Nat) : steps (compact policy (withDead n) (admitted n)) = 10+17*n := by
  refine (congrArg steps (retained n)).trans ?_
  have j := (uniform_compile unitMeaning (shared n)).pair_instructions
    (uniform_compile unitMeaning (.unit : Term SmallOp [.base] .unit)) []
  unfold steps compileCode
  refine (Program.instructions_append _ _).trans ?_
  refine (congrArg (· + 1) j).trans ?_
  refine (congrArg (fun v => v+1+7+1) (small n)).trans ?_
  omega
end FirstOrderCompiler.Support.Example

namespace FirstOrderCompiler.Support.Deep
open Representation StackMachine Resources.FoldCompiler

def chain : Nat → Ty
  | 0 => .unit
  | n+1 => .prod .base (chain n)

inductive Offer : Ty → Ty → Type where
  | make (n : Nat) : Offer .unit (chain n)
  | sink : Offer .base .unit

def policy : Policy Offer
  | _, _, .sink => true
  | _, _, .make _ => false

def dead (n : Nat) : Term Offer [.base] .base :=
  .letE (.prim (.make n) .unit) (.var (.there .here))

def kept (n : Nat) : Term (Allowed policy) [.base] .base :=
  compact policy (dead n) (by rfl)

example : check policy (.prim (.make 0) (.unit : Term Offer [.unit] .unit)) = true := rfl

/-- An always available unit input exercises a provider on the empty carrier. -/
def consume : Term Offer [.unit] .unit :=
  .prim .sink (.fst (.prim (.make 1) .unit))

def provider : Algebra (Allowed policy) Empty
  | _, _, ⟨.sink, _⟩, _ => ()
  | _, _, ⟨.make _, h⟩, _ => by contradiction

theorem no_extension (g : Algebra Offer Empty) : False :=
  Empty.elim (g (.make 1) ()).1

theorem supplied :
    collect .unit (eval (partialOp policy provider) consume ((), ())) = some () :=
  (compact_sound policy consume (by rfl)).collect_eq provider ()

example : compact policy consume (by rfl) = .unit := rfl

theorem before (n : Nat) : (compileCode (dead n) []).instructions = 11 := by
  unfold dead compileCode
  rw [instructions_letE]
  rfl

theorem filler (n : Nat) :
    (compileCode (emptyCode (Allowed policy) [.base] (chain n)) []).instructions = 1+8*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold compileCode at *
    have h := (uniform_compile unitMeaning (emptyCode (Allowed policy) [.base] .base)).pair_instructions
      (uniform_compile unitMeaning (emptyCode (Allowed policy) [.base] (chain n))) []
    refine h.trans ?_
    rw [ih]
    change 1+(1+8*n)+7 = _
    omega

theorem after (n : Nat) : (compileCode (kept n) []).instructions = 10+8*n := by
  change (compileCode (.letE (emptyCode (Allowed policy) [.base] (chain n))
    (.var (.there .here))) []).instructions = _
  unfold compileCode
  rw [instructions_letE]
  have h := filler n
  unfold compileCode at h
  rw [h]
  change 1+8*n+7+2 = _
  omega

end FirstOrderCompiler.Support.Deep
