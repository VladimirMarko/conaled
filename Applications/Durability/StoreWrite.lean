import Applications.Durability.StoreRead

/-! Append and checkpoint under a monotone allocation frontier.
Persistence precedes the atomic choice of root and length. -/
namespace Durability.Store
variable {P : Type} {xs : List (Record P)} {d u : Store P}

def empty : Store P := ⟨fun _ => none,emptyRoot,0,0⟩

theorem valid_empty : (empty (P := P)).Valid [] := ⟨empty_rep _,rfl,fun _ _ => rfl⟩

def append (d : Store P) (e : Record P) : Store P :=
  ⟨put d.disk d.next (.node d.root.tail e),⟨d.root.checkpoint,some d.next⟩,
    d.count+1,d.next+1⟩

def checkpoint (d : Store P) (xs : List (Record P)) : Store P :=
  let p := checkpointPlan d.disk xs d.next
  ⟨overlay p.writes d.disk,p.root,xs.length,d.next+xs.length+1⟩

/-- The fresh cells have persisted, but the old root still governs reads. -/
def pending (d u : Store P) : Store P := {u with root := d.root,count := d.count}

structure Staged (d u : Store P) (ys : List (Record P)) : Prop where
  extendsDisk : Extends d.disk u.disk
  valid : u.Valid ys

theorem Valid.pending {ys} (v : d.Valid xs) (w : Staged d u ys) :
    (d.pending u).Valid xs :=
  ⟨v.rep.mono w.extendsDisk,v.size,w.valid.free⟩

theorem Valid.append (v : d.Valid xs) (e : Record P) :
    Staged d (d.append e) (xs ++ [e]) := by
  have fresh := v.free _ le_rfl
  let p := appendPlan d.disk d.root xs v.rep d.next e fresh
  have eq : overlay p.writes p.source = (d.append e).disk := by
    funext i
    by_cases h : i = d.next <;> simp [p,appendPlan,Store.append,overlay,put,h]
  refine ⟨extends_put _ _ _ fresh,?_,by simp [Store.append,v.size],?_⟩
  · rw [← eq]
    exact p.valid
  · intro i hi
    change d.next + 1 ≤ i at hi
    simp [Store.append,put,show i ≠ d.next by omega,v.free i (by omega)]

theorem Valid.checkpoint (v : d.Valid xs) (ys : List (Record P)) :
    Staged d (d.checkpoint ys) ys := by
  have away (i : Nat) (out : i < d.next ∨ d.next + ys.length < i) :
      (d.checkpoint ys).disk i = d.disk i := by
    have ne : i ≠ d.next + ys.length := by omega
    simp [Store.checkpoint,checkpointPlan,overlay,checkpointWrites,put,ne,
      copy_outside ys (fun _ => none) d.next i (by omega)]
  refine ⟨?_,(checkpointPlan d.disk ys d.next).valid,rfl,?_⟩
  · intro i c hit
    have lt : i < d.next := by
      by_contra! ge
      rw [v.free i ge] at hit
      contradiction
    exact (away i (.inl lt)).trans hit
  · intro i hi
    change d.next + ys.length + 1 ≤ i at hi
    exact (away i (.inr hi)).trans (v.free i (by omega))

/-- Release the addresses below a newly selected checkpoint only
once no reader or recovery still needs the old root. -/
def release (u : Store P) (start : Nat) : Store P :=
  {u with disk := fun i => if i < start then none else u.disk i}

theorem Valid.release (v : d.Valid xs) (ys : List (Record P)) :
    ((d.checkpoint ys).release d.next).Valid ys := by
  have eq : ((d.checkpoint ys).release d.next).disk =
      overlay (checkpointWrites d.next ys) (fun _ => none) := by
    funext i
    by_cases lt : i < d.next
    · simp [Store.release,lt,overlay,checkpointWrites,put,show i ≠ d.next + ys.length by omega,
        copy_outside ys (fun _ => none) d.next i (.inl lt)]
    · simp [Store.release,lt,Store.checkpoint,checkpointPlan,v.free i (Nat.le_of_not_lt lt),overlay]
  refine ⟨?_,rfl,?_⟩
  · rw [eq]
    exact checkpoint_rep _ _ _
  · intro i hi
    simp [Store.release,(v.checkpoint ys).valid.free i hi]

end Durability.Store
