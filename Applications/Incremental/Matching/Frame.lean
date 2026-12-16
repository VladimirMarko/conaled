import Applications.Incremental.Matching.Packet

/-! Use the raw frame length to choose how to apply grouped changes.
The size can overpredict a scan, but costs no per-group increment. -/
namespace Incremental.Matching.Delay
open Dijkstra.Store
variable {n : Nat}

structure Frame (n : Nat) where
  raw : Batch n
  size : Nat
  valid : raw.length = size

namespace Frame

def send (s : Slots n) : List (Frame n) → List (Packet n)
  | [] => []
  | p::ps =>
    let z := group s p.raw
    ⟨z.2,p.size⟩ :: send z.1 ps

theorem covers {s : Slots n} (ok : Clear s) (ps : List (Frame n)) :
    Covers (ps.map raw) (send s ps) := by
  induction ps generalizing s with
  | nil => exact .nil
  | cons p ps ih =>
    rw [send,List.map_cons]
    exact .cons (by simp [eq_blank ok]) (ih (group_spec ok p.raw).1)

theorem delivered {x : World n} {d : Device n} (h : Correct x d) (ps : List (Frame n)) :
    let v := stream (lower cross) (3*n/4) d (send d.scratch ps)
    Correct ((ps.map raw).foldl submit x) v.1 ∧ v.2 = oracle x (ps.map raw) :=
  stream_ok h (covers h.2.1 ps) _

theorem drain_le (s : Slots n) (p : Batch n) : (drain s p).2.length ≤ p.length := by
  induction p generalizing s with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    have g := ih (write s a.1 0)
    rw [drain];split <;> simp only [List.length_cons] <;> omega

def move (n k : Nat) : Move := if k ≤ 3*n/4 then .compact else .scan

theorem price_gap (n k m : Nat) (h : k ≤ m) (w : Bool) :
    price n k w (move n m) ≤ price n k w (dropTrace n k true) + 4*(m-k) := by
  rw [cold_price]
  unfold move
  cases w <;> split <;> simp [price,Move.active] <;> omega

def runCost (d : Device n) : List (Frame n) → Nat
  | [] => 0
  | p::ps =>
    let m := move n p.size
    charge d p.raw m + runCost (fire (lower cross) (fun _ _ => m) d p.raw).1 ps

def excess (ps : List (Frame n)) :=
  (ps.map fun p => p.size - (group (blank n) p.raw).2.length).sum

theorem regret {x : World n} {d : Device n} (h : Correct x d) (ps : List (Frame n)) :
    runCost d ps ≤ onlinePaid false (bounded (3*n/4)) d (ps.map raw) + 4*excess ps := by
  rw [bounded_eq]
  have e : onlinePaid false (chooseBatch true) d (ps.map raw) = _ :=
    online_expense h _ false (fun k => dropTrace n k true)
  rw [e]
  clear e
  induction ps generalizing x d with
  | nil => simp [runCost,excess,expense,finish,widths]
  | cons p ps ih =>
    let m := move n p.size
    let t := fire (lower cross) (fun _ _ => m) d p.raw
    have a : Correct (submit x p.raw) t.1 := (fire_ok h (fun _ _ => m) p.raw).1
    have b := active_step h p.raw m
    have r := ih a
    have l : (group (blank n) p.raw).2.length ≤ p.size := by
      rw [← p.valid]
      exact drain_le _ _
    rw [runCost,List.map_cons,widths]
    change charge d p.raw m + runCost t.1 ps ≤ _
    by_cases z : width x p.raw = 0
    · simp only [z,ite_true,Prod.mk.injEq] at b
      have live : t.1.live = d.live := b.1
      rw [live] at r
      rw [b.2]
      simp only [z,ite_true,excess,List.map_cons,List.sum_cons] at r ⊢
      omega
    · simp only [z,ite_false,Prod.mk.injEq] at b
      have live : t.1.live = false := by
        rw [show t.1.live = m.active from b.1]
        unfold m move
        split <;> rfl
      have w : width x p.raw = (group (blank n) p.raw).2.length := by
        simp only [width] at z ⊢
        split
        · rfl
        · rename_i he; simp [he] at z
      rw [live] at r
      have g := price_gap n _ _ l d.live
      rw [← w] at g
      rw [b.2]
      simp only [z,ite_false,List.map_cons,expense,(drop_ok _ _ _).2,
        excess,List.sum_cons,← w] at r ⊢
      unfold m
      omega

theorem step {x : World n} {d : Device n} (h : Correct x d) (p : Frame n) :
    receive (lower cross) (3*n/4) d ⟨(group d.scratch p.raw).2,p.size⟩ =
      fire (lower cross) (fun _ _ => move n p.size) d p.raw := by
  exact receive_eq _ _ h p.raw _ (by simp [eq_blank h.2.1])

def records (ps : List (Frame n)) := (ps.map size).sum

theorem accounting (ps : List (Frame n)) :
    excess ps + emitted (ps.map raw) = records ps := by
  induction ps with
  | nil => simp [records,excess,emitted]
  | cons p ps ih =>
    have h : (group (blank n) p.raw).2.length ≤ p.size := p.valid ▸ drain_le _ _
    simp only [excess,emitted,records,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem with_delivery {x : World n} {d : Device n} (h : Correct x d)
    (ps : List (Frame n)) (common : Nat)
    (cover : 9*records ps + 10*ps.length ≤ common) :
    9*(common + runCost d ps + 2*ps.length) ≤
      13*(common + onlinePaid false (bounded (3*n/4)) d (ps.map raw)) := by
  have a := regret h ps
  have b := accounting ps
  omega

private theorem margins (ks : List Nat) (ok : ∀ k ∈ ks, k ≤ n) (w : Bool) :
    (ks.map (saved n)).sum ≤ ks.sum ∧
    3*ks.sum ≤ expense n false w (ks.map fun k => (k,dropTrace n k true)) := by
  induction ks generalizing w with
  | nil => simp
  | cons k ks ih =>
    have a := ih (fun j m => ok j (.tail _ m)) false
    have b := ok k List.mem_cons_self
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,expense,
      (drop_ok n k true).2,cold_price]
    unfold saved
    cases w <;> simp <;> unfold saved at a <;> omega

theorem direct_bound {x : World n} {d : Device n} (h : Correct x d)
    (ps : List (Batch n)) (common : Nat) (cover : 21*(widths x ps).sum ≤ common) :
    24*(common + onlinePaid false (fun _ _ => .compact) d ps) ≤
      25*(common + onlinePaid false (bounded (3*n/4)) d ps) := by
  rw [exact_saving h,bounded_eq]
  have e : onlinePaid false (chooseBatch true) d ps = _ :=
    online_expense h ps false (fun k => dropTrace n k true)
  rw [e]
  have a := margins _ (widths_le x ps) d.live
  omega

end Frame
end Incremental.Matching.Delay
