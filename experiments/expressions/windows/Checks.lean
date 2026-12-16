import Requests
import Limit

namespace Recent
open Feedback Feedback.Accounting SquareKit.GuardedStreams
open SquareKit.GuardedStreamCompiler

def two : Code Nat := .delay 7 (.delay 11 (.app Nat.succ .recur))

def fresh (t : Code Nat) (k : Nat) : List Nat :=
  (request (firstMeter t 99) k (0,(first t 99).init)).1.1.map Prod.snd

theorem delay_changed : own two = 2 ∧ fresh two 5 = [7,11,8,12,9] := by decide +kernel

theorem wrong_lag : read 99 2 [11,7] 1 + 1 = 12 ∧ (fresh two 3)[2]? = some 8 :=
  by decide +kernel

theorem lost_initial :
    fresh (.delay 0 (.delay 11 (.app Nat.succ .recur))) 3 = [0,11,1] := by decide +kernel

def both : Code Nat :=
  .zip Nat.add (.ref Projects.P_Rapid.user_totals) (.delay 7 (.ref Projects.P_Rapid.user_totals))

def feed (t : Code Nat) :=
  linked (firstMeter Projects.P_Rapid.user_body ((0,0) : Pair)) t
    (fun _ row => Projects.P_Rapid.user_total row.2) 0

theorem now_and_before :
    (request (feed both) 3 (0,Right.installed.init)).1.1.map Prod.snd = [7,2,7] :=
  by decide +kernel

/-- Delay on the current reference changes the result even when the same
reader can supply the preceding row. -/
theorem stale_schedule :
    (request (feed (.zip Nat.add (.delay 7 (.ref Projects.P_Rapid.user_totals))
      (.delay 7 (.ref Projects.P_Rapid.user_totals)))) 3 (0,Right.installed.init)).1.1.map
        Prod.snd = [14,0,4] := by decide +kernel

theorem storage_after {S A B : Type} {e : Machine (Store S A B) (A × B)}
    {s : Stream A} {z : Stream B} {inv : Nat → S → Prop}
    {t : Code B} (ok : Simulates e (fun n => (s n,z n)) (Keeps inv s z t))
    (n k : Nat) (st : Store S A B) (h : Keeps inv s z t n st) :
    let final := (Progress.advance (run e) (n,st) k).2
    final.2.1.length = min (n+k) (earlier t) ∧
      final.2.2.length = min (n+k) (own t) := by
  have kept := (deliver ok k n st h).2.2.2
  exact ⟨kept.2.1.1, kept.2.2.1⟩

def ThreeSlots (n : Nat) (st : Storage) : Prop :=
  st.1.2.1.length = 0 ∧ st.1.2.2.length = min n 1 ∧
  st.2.1.length = min n 1 ∧ st.2.2.length = min n 1

def measured (t : Code Pair) (u : Code Nat) (total : Pair → Nat) :=
  linked (firstMeter t ((0,0) : Pair)) u (fun _ row => total row.2) 0

theorem bounded {t : Code Pair} {u : Code Nat} {total : Pair → Nat}
    {s : Stream Pair} {z : Stream Nat}
    (ok : Simulates (plan t u total) (fun i => (((),s i),z i)) (Buffers t u s z))
    (lags : earlier t = 0 ∧ own t = 1 ∧ earlier u = 1 ∧ own u = 1)
    (n k : Nat) (st : Storage) (h : Buffers t u s z n st) :
    let last := (request (measured t u total) k (n,st)).1.2
    Buffers t u s z (n+k) last.2 ∧ ThreeSlots (n+k) last.2 := by
  unfold measured
  rw [request_value (plan_erases t u total)]
  have kept := (deliver ok k n st h).2.2.2
  have sizes := storage_after (s := fun i => ((),s i)) (z := z) (t := u)
    (inv := Keeps (fun _ _ => True) (fun _ => ()) s t) ok n k st h
  exact ⟨kept, kept.1.2.1.1.trans (by simp [lags.1]),
    kept.1.2.2.1.trans (by rw [lags.2.1]), sizes.1.trans (by rw [lags.2.2.1]),
    sizes.2.trans (by rw [lags.2.2.2])⟩

open Projects.P_Cross in
theorem Left.storage (k : Nat) :
    ThreeSlots k (request (measured user_body user_count user_total) k
      (0,Left.installed.init)).1.2.2 := by
  simpa only [Nat.zero_add] using
    (bounded (t := user_body) (u := user_count) (total := user_total)
      Left.correct (by decide +kernel) 0 k _ Left.correct.start).2

open Projects.P_Rapid in
theorem Right.storage (k : Nat) :
    ThreeSlots k (request (measured user_body user_count user_total) k
      (0,Right.installed.init)).1.2.2 := by
  simpa only [Nat.zero_add] using
    (bounded (t := user_body) (u := user_count) (total := user_total)
      Right.correct (by decide +kernel) 0 k _ Right.correct.start).2

end Recent
