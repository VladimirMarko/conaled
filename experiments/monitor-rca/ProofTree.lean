import ProofLeaves

/-! Conjunctions of two kinds of derivation under one shared scheme instance. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

inductive Goal where
  | inductionOf (b : Bool)
  | members
  | both (l r : Goal)
  deriving DecidableEq, Repr

def Goal.sentence : Goal → Sentence
  | .inductionOf b => scheme b
  | .members => pair
  | .both p q => p.sentence ⋏ q.sentence

/-- Names on different branches may coincide. Within a branch both are live. -/
inductive Plan where
  | identity
  | choose (outer inner : UInt8) (fresh : outer ≠ inner) (test : Bool)
  | join (left right : Plan)
  deriving DecidableEq, Repr

namespace Plan

def target (b : Bool) : Plan → Goal
  | .identity => .inductionOf b
  | .choose .. => .members
  | .join p q => .both (target b p) (target b q)

def derive (b : Bool) : (p : Plan) → D (ctx b + ⦃emb (target b p).sentence⦄)
  | .identity => File.identity b
  | .choose _ _ _ test => by
    let d := generalizeBoth test
    have a : D ⦃emb pair⦄ := by
      rw [zero_add] at d
      exact d
    rw [add_comm]
    exact ⟨.weakening a.val, .weakening a.property⟩
  | .join p q =>
    let d := derive b p
    let e := derive b q
    ⟨.and d.val e.val, .and d.property e.property⟩

def proof (b : Bool) (p : Plan) : Checked (target b p).sentence where
  axioms := ⦃scheme b⦄
  axioms_mem := by simpa using scheme_mem b
  derivation := by
    change D ((⦃(target b p).sentence⦄ + ∼⦃scheme b⦄).map emb)
    have e : emb (∼scheme b) = ∼emb (scheme b) := by simp [emb]
    rw [Multiset.map_add, Multiset.map_atom, add_comm]
    simpa only [Multiset.tilde_def, Multiset.map_atom, e, ctx] using derive b p

end Plan
end ReverseMath.Monitor.Restricted.File
