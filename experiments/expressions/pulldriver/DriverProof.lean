import Driver

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull.Driver
open FirstOrderCompiler
variable {s t : Ty} (i : Image s t)

private theorem head (n : Nat) (cursor : Option (V (layout s t))) (r : List Pair) :
    exec (lower i) (gas n) .head ⟨n,cursor,none,r⟩ =
      some (Prod.map (r.reverse ++ ·) id (Pulls.run (sticky i.step) cursor n)) := by
  induction n generalizing cursor r with
  | zero => simp [gas,exec,lower,Pulls.run]
  | succ n ih =>
    have cost : gas (n+1) = gas n + 4 := by unfold gas; omega
    rw [cost]
    cases cursor with
    | none =>
      rw [stopped]
      simp [exec,lower]
    | some a =>
      change exec (lower i) (gas n) .head
        (File.flush (File.call ⟨n,some a,none,r⟩ i.step)) = _
      rcases h : i.step a with (_|⟨v,b⟩)|b
      · simp [File.call,h,File.flush,ih,Pulls.run,sticky,stopped]
      · simp [File.call,h,File.flush,ih,Pulls.run,sticky,List.append_assoc,Prod.map]
      · simp [File.call,h,File.flush,ih,Pulls.run,sticky]

theorem resumed (c : Option (V (layout s t))) (n : Nat) :
    more (lower i) c n = some (Pulls.run (sticky i.step) c n) := by
  simpa [more,Prod.map] using head i n c []

theorem fresh (n : Nat) :
    start (lower i) n = some (Pulls.run (sticky i.step) (some i.beginAt) n) :=
  resumed i _ _

private theorem append (ns : List Nat) (b : Batch (V (layout s t))) :
    ns.foldl (extend (lower i)) (some b) =
      some (ns.foldl (Pulls.resume (sticky i.step)) b) := by
  apply List.foldl_hom some (g₁ := Pulls.resume (sticky i.step)) (g₂ := extend (lower i))
  intro x n
  simp only [extend,Option.bind_eq_bind,Option.bind_some,resumed,Pulls.resume]
  rfl

theorem reference (ns : List Nat) :
    session (lower i) ns = some (Pulls.run (sticky i.step) (some i.beginAt) ns.sum) := by
  rw [session,fresh,Pulls.run,append,Pulls.history]

theorem emitted (k : Pipeline s t) (ns : List Nat) :
    session (lower (generate k)) ns =
      some (Prod.map id (Option.map save)
        (Pulls.run (sticky k.tick) (some k.beginAt) ns.sum)) := by
  rw [reference,initialization]
  exact congrArg some (cuts (transition k) (some k.beginAt) ns.sum)

theorem selected (k : Offer) (ns : List Nat) :
    session (lower (generate k.selected)) ns =
      some (Prod.map id (Option.map (projectAt k.base k.left.select.2 k.right.select.2))
        (Pulls.run (sticky k.base.tick) (some k.base.beginAt) ns.sum)) := by
  have h := small_replay k.base k.left.select.2 k.right.select.2 ns
  dsimp only at h
  rw [Pulls.history,Pulls.history] at h
  exact (reference _ ns).trans (congrArg some h)

end StreamBlocks.Pull.Driver
