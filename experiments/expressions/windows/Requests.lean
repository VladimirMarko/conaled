import Price

namespace Recent
open Resources Feedback Feedback.Accounting
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler
variable {A B S : Type}

def request (cost : Meter S A) : Nat → Nat × S → Counted (List A × Nat × S)
  | 0, st => Resources.pure ([],st)
  | k+1, (n,x) =>
    Resources.bind (cost n x) fun (a,y) =>
    Resources.bind (request cost k (n+1,y)) fun (as,z) =>
      ((a::as,z),(0,0,0,0,1))

theorem request_value {cost : Meter S A} {e : Machine S A} (h : Erases cost e)
    (k : Nat) (st : Nat × S) :
    (request cost k st).1 = (Progress.unfold (run e) st k, Progress.advance (run e) st k) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    obtain ⟨n,x⟩ := st
    simp only [request,Resources.bind_value,h _ _,ih,Progress.unfold,Progress.advance,run]

def slice (cost : Meter S A) (x : S) (p : A → B) (n : Nat) : Counted (List B) :=
  Resources.bind (request cost n (0,x)) fun r => (r.1.map p,(0,0,0,n,n))

def rapid (ns : List Nat) : Counted (List (List Pair) × Unit) :=
  let meter := firstMeter Projects.P_Rapid.user_body ((0,0) : Pair)
  serve (restart (first Projects.P_Rapid.user_body (0,0)).init
    (fun n x => slice meter x Prod.snd n)) ns ()


open Projects.P_Rapid

theorem rapid_exact (ns : List Nat) :
    (rapid ns).1 = (ns.map Projects.P_Grow.entry_grow.execute, ()) := by
  apply Eq.trans (repeated _ _ ns)
  suffices h : (fun n => (slice (firstMeter user_body ((0,0) : Pair))
      (first user_body (0,0)).init Prod.snd n).1) = Projects.P_Grow.entry_grow.execute by
    exact congrArg (fun f => (ns.map f,())) h
  funext n
  have ok := first_ok user_body user_checked (0,0) (by simp [user_body,Uses])
  rw [(Delivered.changed n).1, ← CheckedFeedback.second.1]
  simp only [slice,Resources.bind_value,request_value (first_erases user_body ((0,0) : Pair)),
    (deliver ok n 0 _ ok.start).1,List.map_map]
  simp [Function.comp_def,user_values,Projects.P_Growth.user_start]
  rfl

end Recent
