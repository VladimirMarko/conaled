import Plan
import AuthorFile_Cross
import AuthorFile_Rapid

namespace Recent
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler Feedback
variable {A : Type}

def tick : Machine Unit Unit := ⟨(),fun _ _ => ((),())⟩

theorem ticks : Simulates tick (fun _ => ()) (fun _ _ => True) :=
  ⟨trivial,fun _ _ _ => ⟨rfl,trivial⟩⟩

def first (t : Code A) (seed : A) : Machine (Store Unit Unit A) (Unit × A) :=
  append tick (operations A) t (fun _ _ => seed) seed

theorem first_ok (t : Code A) (g : guarded t = true) (seed : A)
    (closed : ∀ r, ¬ Uses r t) :
    Simulates (first t seed) (fun n => ((),result t g seed n))
      (Keeps (fun _ _ => True) (fun _ => ()) (result t g seed) t) :=
  ordered ticks (realizes A) g (solves t g seed) seed
    (fun r _ h => False.elim (closed r h))

abbrev Pair := Nat × Nat
abbrev Rows := (Unit × Pair) × Nat
abbrev Storage := Store (Store Unit Unit Pair) (Unit × Pair) Nat

def plan (t : Code Pair) (u : Code Nat) (total : Pair → Nat) : Machine Storage Rows :=
  append (first t (0,0)) (operations Nat) u (fun _ row => total row.2) 0

def Buffers (t : Code Pair) (u : Code Nat) (s : Stream Pair) (z : Stream Nat)
    (n : Nat) (st : Storage) : Prop :=
  Keeps (Keeps (fun _ _ => True) (fun _ => ()) s t) (fun i => ((),s i)) z u n st

theorem plan_ok (t : Code Pair) (u : Code Nat) (total : Pair → Nat)
    (g : guarded t = true) (h : guarded u = true)
    (closed : ∀ r, ¬ Uses r t)
    (wired : ∀ r, Uses r u → r = lift total (result t g (0,0))) :
    Simulates (plan t u total)
      (fun n => (((),result t g (0,0) n),result u h 0 n))
      (Buffers t u (result t g (0,0)) (result u h 0)) := by
  refine ordered (first_ok t g (0,0) closed) (realizes Nat) h (solves u h 0) 0 ?_
  intro r i hr
  rw [wired r hr]
  rfl

namespace Left
open Projects.P_Cross

def installed := plan user_body user_count user_total

theorem correct : Simulates installed (fun n => (((),user_values n),user_sums n))
    (Buffers user_body user_count user_values user_sums) :=
  plan_ok user_body user_count user_total user_checked user_safe
    (by simp [user_body,Uses]) (by simp [user_count,Uses,user_totals,user_values];rfl)

end Left

namespace Right
open Projects.P_Rapid

def installed := plan user_body user_count user_total

theorem correct : Simulates installed (fun n => (((),user_values n),user_sums n))
    (Buffers user_body user_count user_values user_sums) :=
  plan_ok user_body user_count user_total user_checked user_safe
    (by simp [user_body,Uses]) (by simp [user_count,Uses,user_totals,user_values];rfl)

end Right
end Recent
