import Examples.NestedLookup

/-! Redirect a projected binding search when an expression changes scope.
Preserve only the internal reads made before crossing the boundary. -/

namespace Examples.Nested
open Incremental.Lookup

def graft (d : Nat) (old : Nat × Entry) (outside : Unit → Nat × Entry) :=
  if old.1 < d then old else
    let result := outside ()
    (result.1+d,result.2)

/-- Invisible changes outside the internal observations may accompany a move. -/
theorem graft_changed (x y : Nat × String → Entry) (s : String)
    (inner src dst : List Nat)
    (keep : ∀ i ∈ inner.take ((code x s (inner ++ src)).1 + 1), x (i,s) = y (i,s)) :
    graft inner.length (code x s (inner ++ src)) (fun _ => code y s dst) =
    code y s (inner ++ dst) := by
  induction inner with
  | nil => simp [graft]
  | cons i l ih =>
    simp only [List.take_succ_cons,List.forall_mem_cons] at keep
    have e := keep.1
    rw [List.cons_append,List.cons_append,code,code,e]
    by_cases hit : y (i,s) = .absent
    · have eq : (code x s ((i::l)++src)).1 = (code x s (l++src)).1+1 := by
        simp [code,e,hit]
      rw [eq] at keep
      specialize ih keep.2
      unfold graft at *
      simp only [hit,ite_true,List.length_cons,Nat.add_lt_add_iff_right] at *
      split at ih
      · rename_i lt; rw [ite_eq_left lt,ih]
      · rename_i ge; rw [ite_eq_right ge,← ih]; simp [Nat.add_assoc]
    · simp [hit,graft]

variable {I : Type}

def moved (name : String) (inside : I → List Nat) (dst : List Nat) :
    Projection I Nat (Nat × String) Entry where
  cell i := (scopes name).cell (inside i ++ dst)
  stop := .stop

def redirect (prior : I → Nat × Entry) (inside : I → List Nat)
    (outside : Unit → Nat × Entry) (i : I) :=
  expand 0 (graft (inside i).length (prior i) outside)

theorem future (x y : Nat × String → Entry) (s : String)
    (inside : I → List Nat) (src dst : List Nat)
    (prior : I → Nat × Entry) (ok : ∀ i, prior i = code x s (inside i ++ src))
    (keep : ∀ i, ∀ j ∈ (inside i).take ((code x s (inside i ++ src)).1+1), x (j,s) = y (j,s))
    (n : Nat) (fuel : ∀ i, (inside i ++ dst).length < n)
    (edits : List ((Nat × String) × Entry)) (i : I) :
    let p := moved s inside dst
    let q := lookupAt 0 n
    let u := (y,redirect prior inside (fun _ => code y s dst))
    (edits.foldl (p.step q) u).2 i =
      expand 0 (code (edits.foldl change y) s (inside i ++ dst)) := by
  intro p q u
  have fresh (t : Nat × String → Entry) (j : I) :
      q.run (p.view t j) = expand 0 (code t s (inside j ++ dst)) := by
    have f := fuel j
    exact exact_code t s (inside j ++ dst) 0 n (by omega) (by omega)
  rw [p.restored q u _ edits i,fresh]
  intro j
  rw [fresh]
  dsimp only [u,redirect]
  rw [ok]
  exact congrArg (expand 0) (graft_changed x y s (inside j) src dst (keep j))

private def locals (y : Nat × String) : Entry :=
  if y = (7,"x") || y = (8,"x") then .binder y.1
  else if y = (2,"P") then .binder 2
  else if y = (23,"u") then .binder 23
  else .absent

private def frames (under : Bool) := if under then [23] else ([] : List Nat)

private theorem removed (under : Bool) (n : Nat) (h : 3 < n) :
    let edits := [((8,"x"),Entry.absent)]
    let p := moved "x" frames [8,2]
    let old := fun b => code locals "x" (frames b ++ [7,2])
    let q := lookupAt 0 n
    let u := (locals,redirect old frames (fun _ => code locals "x" [8,2]))
    (expand 0 (old under)).1 = some 7 ∧
    (u.2 under).1 = some 8 ∧
    ((edits.foldl (p.step q) u).2 under).1 = none := by
  intro edits p old q u
  have size : ∀ b, (frames b ++ [8,2]).length < n := by
    intro b; cases b <;> simp [frames] <;> omega
  refine ⟨?_,?_,?_⟩
  · cases under <;> decide +kernel
  · cases under <;> decide +kernel
  · have step := future locals locals "x" frames [7,2] [8,2] old (fun _ => rfl)
      (fun _ _ _ => rfl) n size edits under
    apply Eq.trans (congrArg Prod.fst step)
    cases under <;> decide +kernel

private theorem same_parent :
    let a := moved "P" frames [7,2]
    let b := moved "P" frames [8,2]
    let q := lookupAt 0 4
    let old := q.run (a.view locals true)
    let new := q.run (b.view locals true)
    old = new ∧ a.footprint true old ≠ b.footprint true new ∧
    (b.restore q locals (fun i => q.run (b.view locals i)) ((8,"P"),.binder 8) true).1 = some 8 ∧
    (a.restore q locals (fun i => q.run (a.view locals i)) ((8,"P"),.binder 8) true).1 = some 2 := by
  decide +kernel

end Examples.Nested
