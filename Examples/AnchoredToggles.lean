import Applications.Incremental.LocalFirst
import Examples.OddTransitions

/-! Measure toggle positions from the first advance, even when that advance cancels. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Anchor
open Incremental.Postings.LocalFirst Incremental.Ordered Examples.OddTransitions
open Examples.OrderedRecognition Letter
variable {r : Nat} [NeZero r]

abbrev Mark := First Unit

structure Mask (r : Nat) where
  mark : Mark
  flips : List (Fin r)
  strict : Strict flips

def origin (m : Mark) : Fin r := Fin.ofNat r (m.event.map Prod.fst |>.getD 0 : Nat)

def move (m : Mark) : Fin r := Fin.ofNat r m.width

def shift (a : Fin r) (xs : List (Fin r)) := if a = 0 then xs else translate a xs

theorem sorted (a : Fin r) {xs : List (Fin r)} (h : Strict xs) :
    Strict (shift a xs) := by
  unfold shift
  split
  · exact h
  · exact rotated _ h

theorem shifted (k a : Fin r) (xs : List (Fin r)) :
    k ∈ shift a xs ↔ k-a ∈ xs := by
  unfold shift
  split
  · simp [*]
  · exact mem_translate _ _ _

def incoming (x : Mask r) : OddMask r :=
  ⟨move x.mark, shift (origin x.mark) x.flips, sorted _ x.strict⟩

def join (x y : Mask r) : Mask r :=
  let m := x.mark * y.mark
  let a : Fin r := origin x.mark - origin m
  let b : Fin r := move x.mark + origin y.mark - origin m
  ⟨m,cancel (shift a x.flips) (shift b y.flips),
    strict_cancel (sorted _ x.strict) (sorted _ y.strict)⟩

theorem incoming_join (x y : Mask r) :
    incoming (join x y) = incoming x * incoming y := by
  apply OddTransitions.faithful
  intro s
  change _ = run (OddTransitions.join _ _) _
  rw [run_join]
  have e : move (r := r) (x.mark*y.mark) = move x.mark + move y.mark :=
    by apply Fin.ext; exact Nat.add_mod _ _ _
  simp only [incoming,run,join,shifted,mem_cancel _ (sorted _ x.strict) (sorted _ y.strict),
    e,sub_add_eq_sub_sub,show ∀ a b c : Fin r, a-b-(c-b) = a-c by intros; abel]
  split_ifs <;> grind

def pair (x : Mask r) := (x.mark,incoming x)

theorem injective : Function.Injective (pair (r := r)) := by
  intro x y h
  have hm : x.mark = y.mark := congrArg Prod.fst h
  have hc : (incoming x).flips = (incoming y).flips :=
    congrArg (fun p => p.2.flips) h
  have hf := x.strict.eq_of_mem_iff y.strict (by
    intro i
    have e := congrArg (fun a => i+origin x.mark ∈ a) hc
    simpa [incoming,hm,shifted] using e)
  cases x;cases y;congr

def empty : Mask r := ⟨1,[],.nil⟩
instance : Mul (Mask r) := ⟨join⟩
instance : One (Mask r) := ⟨empty⟩

theorem pair_one : pair (1 : Mask r) = 1 := rfl
theorem pair_mul (x y : Mask r) : pair (x*y) = pair x * pair y :=
  Prod.ext rfl (incoming_join x y)

instance : Monoid (Mask r) where
  one_mul x := injective (by rw [pair_mul,pair_one,one_mul])
  mul_one x := injective (by rw [pair_mul,pair_one,mul_one])
  mul_assoc x y z := injective (by simp only [pair_mul,mul_assoc])

def emit : Letter → Mask r
  | Letter.keep => 1
  | reset => ⟨⟨1,none⟩,[],.nil⟩
  | advance => ⟨⟨0,some (0,())⟩,[0],by simp [Strict]⟩

def runLocal (x : Mask r) (s : Fin r × Fin 2) :=
  (s.1-move x.mark, if s.1-origin x.mark ∈ x.flips then s.2+1 else s.2)

def observeMask (x : Mask r) (s : Fin (r*2)) :=
  finProdFinEquiv (runLocal x (finProdFinEquiv.symm s))

theorem agrees (x : Mask r) (s : Fin (r*2)) :
    observeMask x s = applyMask (incoming x) s := by
  simp [observeMask,applyMask,runLocal,run,incoming,shifted]

def decode : Mask r →* OddMask r where
  toFun := incoming
  map_mul' := incoming_join
  map_one' := rfl

theorem same_emit (a : Letter) :
    decode (r := r) (emit a) = OddTransitions.emit a := by
  cases a <;> rfl

open Sequences.OrderedSummary
theorem decoded (w : List Letter) :
    decode (r := r) (summary emit w) = summary OddTransitions.emit w :=
  (FreeMonoid.hom_map_lift decode emit (FreeMonoid.ofList w)).trans
    (congrArg (fun f : Letter → OddMask r => FreeMonoid.lift f (FreeMonoid.ofList w))
      (funext same_emit))

theorem switched (s : Fin (r*2)) (w : List Letter) (edits : List (Nat × Letter)) :
    let state := observe emit (fun a => observeMask a s)
    let other := observe OddTransitions.emit (fun a => OddTransitions.applyMask a s)
    state.observe (state.replay (state.init w) edits) =
      other.observe (other.replay (other.init w) edits) := by
  refine (history emit (fun a => observeMask a s) w edits).trans ?_
  refine Eq.trans ?_ (history OddTransitions.emit (fun a => OddTransitions.applyMask a s) w edits).symm
  rw [agrees,← decoded]
  rfl

private theorem ambiguous :
    let first := (emit advance * emit advance * emit reset * emit advance : Mask 5)
    let later := (emit reset * emit advance : Mask 5)
    first.mark.event ≠ later.mark.event ∧ first.flips ≠ later.flips ∧
      ∀ s, observeMask first s = observeMask later s := by
  decide +kernel

open Examples.TransitionCodes

theorem full_history (s : Fin (r*2)) (w : List Letter) (es : List (Nat × Letter)) :
    let op := observe emit (fun a => observeMask a s)
    op.observe (op.replay (op.init w) es) =
      (transition (lamps r) (es.foldl (substitutions Letter).update w)).get s :=
  (switched s w es).trans (OddTransitions.full_history s w es)

private theorem branches (s : Fin (r*2)) (w : List Letter) (es fs : List (Nat × Letter)) :
    let op := observe emit (fun a => observeMask a s)
    let t := op.init w
    op.observe (op.replay t es) =
      (transition (lamps r) (es.foldl (substitutions Letter).update w)).get s ∧
    op.observe (op.replay t fs) =
      (transition (lamps r) (fs.foldl (substitutions Letter).update w)).get s :=
  ⟨full_history s w es,full_history s w fs⟩

/-- One pair of children with opposite preferred coordinates, with a
combined displacement of two and a retained inner origin at one. -/
private theorem two_levels :
    let l := (emit reset * emit advance : Mask 5)
    let u := (emit advance * emit reset : Mask 5)
    origin (r := 5) l.mark = move (r := 5) l.mark ∧
    origin (r := 5) u.mark = 0 ∧
    origin (r := 5) (l*u).mark = 1 ∧ move (r := 5) (l*u).mark = 2 ∧
    (l*u).flips = [] := by decide +kernel

/-- Reconstruct the coordinates a fixed layout would have kept. -/
def fixed (layout now : Mask r) :=
  shift (origin now.mark - origin layout.mark) now.flips

theorem fixed_spec (layout now : Mask r) (k : Fin r) :
    k-origin layout.mark ∈ fixed layout now ↔ k-origin now.mark ∈ now.flips := by
  rw [fixed,shifted,sub_sub_sub_cancel_right]

theorem fixed_join (i j k x y : Mask r) :
    fixed k (join x y) =
      cancel (shift (origin i.mark-origin k.mark) (fixed i x))
        (shift (move x.mark+origin j.mark-origin k.mark) (fixed j y)) := by
  have ok : Strict (fixed k (join x y)) := sorted _ (join x y).strict
  apply ok.eq_of_mem_iff
    (strict_cancel (sorted _ (sorted _ x.strict)) (sorted _ (sorted _ y.strict)))
  intro p
  simp only [fixed,shifted,join,mem_cancel _ (sorted _ x.strict) (sorted _ y.strict),
    mem_cancel _ (sorted _ (sorted _ x.strict)) (sorted _ (sorted _ y.strict))]
  abel_nf

/-- The fixed layout has the same flip test, including when a replacement
moves the first surviving toggle past the original anchor. -/
theorem fixed_test (i j k x y : Mask r) (a : Fin r) :
    a-origin k.mark ∈
      cancel (shift (origin i.mark-origin k.mark) (fixed i x))
        (shift (move x.mark+origin j.mark-origin k.mark) (fixed j y)) ↔
      a-origin (join x y).mark ∈ (join x y).flips := by
  rw [← fixed_join, fixed_spec]

private theorem pinned (i j k x y : Mask r) (s : Fin r × Fin 2) :
    let a := origin i.mark-origin k.mark
    let b := move x.mark+origin j.mark-origin k.mark
    let z := cancel (shift a (fixed i x)) (shift b (fixed j y))
    (s.1-move (join x y).mark, if s.1-origin k.mark ∈ z then s.2+1 else s.2) =
      runLocal (join x y) s := by
  simp only [fixed_test,runLocal]

end Examples.Anchor
