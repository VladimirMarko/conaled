import Examples.AssignmentRepair

/-! Two displays of the same dependent repair task. The independent
answer rows exercise item identity, proof choice and scope separately. -/
namespace SquareKit.AssignmentRepair
open IndependentPacket

structure Call where
  id : String
  old : List String
  new : List String
  wasDeep : Bool
  deepNow : Bool
  rank : Fin old.length
  tag : Bool

structure Answer where
  id : String
  n : Nat
  slot : Nat
  rank : Option Nat
  tag : Bool
  deriving DecidableEq, Repr

namespace Call

def item (c : Call) := c.old.get c.rank
def n (c : Call) := c.new.length - 2
def slot (d : Bool) := if d then 1 else 0
def candidates (c : Call) :=
  (List.range c.new.length).filter fun i => c.new[i]? == some c.item

def proposal (c : Call) : Answer :=
  ⟨c.id,c.n,slot c.deepNow,match c.candidates with | [i] => some i | _ => none,c.tag⟩

/-- The judge uses multiplicity and direct lookup, independently of
candidate enumeration. No rank denotes an unresolved request. -/
def accepts (c : Call) (a : Answer) : Bool :=
  c.old.length ≥ 2 && c.new.length == c.n + 2 && a.id == c.id && a.n == c.n &&
  a.tag == c.tag && a.slot == slot c.deepNow &&
    match a.rank with
    | none => c.new.count c.item != 1
    | some i => i < a.n + 2 && c.new[i]? == some c.item && c.new.count c.item == 1

theorem checked (c : Call) (a : Answer) (h : c.accepts a) {i : Nat} (hi : a.rank = some i) :
    a.tag = c.tag ∧ a.slot = slot c.deepNow ∧ c.new[i]? = some c.item ∧
      ∃ j : Fin (key base c.n + 2), j.val = i ∧ readBack base c.n i = some (direct base c.n j) := by
  simp [accepts,hi] at h
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,hn⟩,ht⟩,hs⟩,⟨⟨hb,he⟩,_⟩⟩ := h
  rw [hn] at hb
  exact ⟨ht,hs,he,⟨i,hb⟩,rfl,replay base c.n ⟨i,hb⟩⟩

def goal (c : Call) :=
  let scope := if c.deepNow then "n,p,fresh" else "n,p"
  s!"{c.id} [{scope}] n={c.n} |- snd(pair(n,p)) : B(fst(pair(n,p)))"

def changes (c : Call) :=
  s!"{c.id} n {c.old.length-2}->{c.n}, p {slot c.wasDeep}->{slot c.deepNow}, {c.item} at {c.rank.val} -> [{String.intercalate "," (c.candidates.map toString)}], tag {c.tag.toNat}"

end Call

def trees := ["ash","elm","oak","fir"]
def more := ["fir","oak","yew","ash","elm"]
def beasts := ["fox","bee","owl","ant","yak","ram"]
def short := ["ram","bee","fox","bee"]

def calls : List Call :=
  [⟨"A",trees,more,false,true,⟨1,by decide⟩,false⟩,
   ⟨"B",trees,more,true,false,⟨3,by decide⟩,true⟩,
   ⟨"C",trees,more,true,true,⟨1,by decide⟩,true⟩,
   ⟨"D",trees,more,false,false,⟨2,by decide⟩,false⟩,
   ⟨"E",more,trees,true,false,⟨4,by decide⟩,false⟩,
   ⟨"F",more,trees,false,true,⟨2,by decide⟩,true⟩,
   ⟨"G",more,trees,false,false,⟨0,by decide⟩,true⟩,
   ⟨"H",more,trees,true,true,⟨4,by decide⟩,true⟩,
   ⟨"I",beasts,short,false,true,⟨1,by decide⟩,true⟩,
   ⟨"J",beasts,short,true,false,⟨5,by decide⟩,false⟩,
   ⟨"K",beasts,short,true,true,⟨0,by decide⟩,true⟩,
   ⟨"L",beasts,short,false,false,⟨4,by decide⟩,false⟩]

/-- Both submissions, which also matched the independent answer key. -/
def submitted : List Answer :=
  [⟨"A",3,1,some 4,false⟩,
   ⟨"B",3,0,some 0,true⟩,
   ⟨"C",3,1,some 4,true⟩,
   ⟨"D",3,0,some 1,false⟩,
   ⟨"E",2,0,some 1,false⟩,
   ⟨"F",2,1,none,true⟩,
   ⟨"G",2,0,some 3,true⟩,
   ⟨"H",2,1,some 1,true⟩,
   ⟨"I",2,1,none,true⟩,
   ⟨"J",2,0,some 0,false⟩,
   ⟨"K",2,1,some 2,true⟩,
   ⟨"L",2,0,none,false⟩]

example : calls.map Call.proposal = submitted := by decide
example : (calls.zip submitted).all (fun p => p.1.accepts p.2) = true ∧
    calls.length = submitted.length := by decide

/-- E's old rank has fallen off the end, while A's now designates oak. -/
example : readBack base 2 4 = none :=
  readBack_eq_none_of_out_of_bounds base 2 4 (by decide)

example : readBack base 3 1 = some (direct base 3 ⟨1,by decide⟩) ∧
    more[1]? ≠ some "elm" ∧ more[4]? = some "elm" :=
  ⟨replay base 3 ⟨1,by decide⟩, by decide⟩

/-- Stale bound, capture, stale rank, switched proof and ambiguous choice. -/
example :
    calls[0].accepts ⟨"A",2,1,some 4,false⟩ = false ∧
    calls[0].accepts ⟨"A",3,0,some 4,false⟩ = false ∧
    calls[0].accepts ⟨"A",3,1,some 1,false⟩ = false ∧
    calls[0].accepts ⟨"A",3,1,some 4,true⟩ = false ∧
    calls[8].accepts ⟨"I",2,1,some 1,true⟩ = false := by decide

/-- Each scope has a residual judgment and the indicated application
of the shared proof. Concrete ranks are checked separately. -/
def Call.derivation (c : Call) (a : Answer) (_ : c.accepts a) :=
  if c.deepNow then
    Sum.inr (later base a.tag)
  else
    Sum.inl (earlier base a.tag)

def Call.selected (c : Call) (a : Answer) :=
  if c.deepNow then choice (second a.tag base) else choice (first a.tag base)

theorem Call.preserved (c : Call) (a : Answer) (h : c.accepts a) :
    c.selected a = some c.tag := by
  have ht : a.tag = c.tag := by
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1.2
  rw [selected,ht]
  split <;> rfl

example : (calls[0].derivation submitted[0] (by decide)).isRight = true ∧
    (calls[1].derivation submitted[1] (by decide)).isLeft = true := ⟨rfl,rfl⟩


example : ∃ j : Fin (key base 3 + 2), j.val = 4 ∧ readBack base 3 4 = some (direct base 3 j) :=
  (Call.checked calls[0] submitted[0] (by decide) (i := 4) rfl).2.2.2

example : calls[2].selected submitted[2] = some true :=
  Call.preserved _ _ (by decide : calls[2].accepts submitted[2])

def display (diff : Bool) :=
  String.intercalate "\n" (calls.map Call.goal ++ if diff then calls.map Call.changes else [])

end SquareKit.AssignmentRepair
