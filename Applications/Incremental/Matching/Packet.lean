import Applications.Incremental.Matching.DelaySchedule

/-! A producer supplies grouped changes once. Each reader validates
against its own counts. Size information affects only the choice of update. -/
namespace Incremental.Matching.Delay
open Dijkstra.Store
variable {n : Nat}

structure Packet (n : Nat) where
  groups : Batch n
  size : Nat

def Packet.prepend (u : Fin n × Counts) (p : Packet n) : Packet n :=
  ⟨u::p.groups,p.size+1⟩

def counted (v : Slots n) : Batch n → Slots n × Packet n
  | [] => (v,⟨[],0⟩)
  | a::p =>
    let d := lookup v a.1
    let t := counted (write v a.1 0) p
    if d = 0 then t else (t.1,t.2.prepend (a.1,d))

def pack (q : Batch n) : Packet n := ⟨q,q.length⟩

theorem counted_eq (v : Slots n) (p : Batch n) :
    counted v p = ((drain v p).1,pack (drain v p).2) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => simp [drain,counted,ih,pack,Packet.prepend];split <;> rfl

def produce (v : Slots n) (p : Batch n) := counted (accum (·+·) v p) p

theorem produce_eq (v : Slots n) (p : Batch n) :
    produce v p = ((group v p).1,pack (group v p).2) := counted_eq _ _

def execute (e : Expr) (f : Pick n) (d : Device n) (q : Batch n) : Device n × Output :=
  prepared e f d d.scratch q

def fromSize (t k : Nat) : Pick n := fun _ _ => if k ≤ t then .compact else .scan

def receive (e : Expr) (t : Nat) (d : Device n) (p : Packet n) :=
  execute e (fromSize t p.size) d p.groups

def dispatch (t : Nat) (p : Packet n) : Batch n × Move :=
  (p.groups, if p.size ≤ t then .compact else .scan)

def runTagged (e : Expr) (d : Device n) (p : Batch n × Move) :=
  execute e (fun _ _ => p.2) d p.1

theorem runTagged_dispatch (e : Expr) (t : Nat) (d : Device n) (p : Packet n) :
    runTagged e d (dispatch t p) = receive e t d p := rfl

theorem receive_eq (e : Expr) (t : Nat) {d : Device n} {x : World n} (h : Correct x d)
    (p : Batch n) (z : Packet n) (g : z.groups = (group (blank n) p).2) :
    receive e t d z = fire e (fromSize t z.size) d p := by
  have fresh : (group d.scratch p).1 = d.scratch :=
    (eq_blank (group_spec h.2.1 p).1).trans (eq_blank h.2.1).symm
  rw [← eq_blank h.2.1] at g
  simp only [receive,execute,fire,g,fresh]

theorem receive_produce (e : Expr) (t : Nat) {d : Device n} {x : World n} (h : Correct x d)
    (p : Batch n) :
    receive e t d (produce (blank n) p).2 = fire e (bounded t) d p := by
  rw [produce_eq,receive_eq e t h p _ rfl,fire_local e d p (bounded t)]
  simp [pack,bounded,byDrop,eq_blank h.2.1]
  rfl

theorem runTagged_produce (e : Expr) (t : Nat) {d : Device n} {x : World n} (h : Correct x d)
    (p : Batch n) :
    runTagged e d (dispatch t (produce (blank n) p).2) = fire e (bounded t) d p :=
  (runTagged_dispatch ..).trans (receive_produce e t h p)

def stream (e : Expr) (t : Nat) (d : Device n) :
    List (Packet n) → Device n × List Output
  | [] => (d,[])
  | p::ps =>
    let z := receive e t d p
    let v := stream e t z.1 ps
    (v.1,z.2::v.2)

def oracle (x : World n) : List (Batch n) → List Output
  | [] => []
  | p::ps =>
    letI : Decidable (Legal (adjust x.val p)) := by unfold Legal; infer_instance
    let y := submit x p
    let z : ℤ := fresh y.val
    (decide (Legal (adjust x.val p)),z,z-(fresh x.val : ℤ),positive z)::oracle y ps

def Covers (xs : List (Batch n)) (ys : List (Packet n)) :=
  List.Forall₂ (fun p z => z.groups = (group (blank n) p).2) xs ys

theorem stream_ok {x : World n} {d : Device n} (h : Correct x d)
    {xs : List (Batch n)} {ys : List (Packet n)} (hxy : Covers xs ys) (t : Nat) :
    let v := stream (lower cross) t d ys
    Correct (xs.foldl submit x) v.1 ∧ v.2 = oracle x xs := by
  induction hxy generalizing x d with
  | nil => exact ⟨h,rfl⟩
  | @cons p z ps zs g _ ih =>
    obtain ⟨ok,a,b,c,f⟩ := fire_ok h (fromSize t z.size) p
    have rest := ih ok
    rw [stream, receive_eq _ t h p _ g]
    refine ⟨rest.1,?_⟩
    simp only [oracle,rest.2,List.cons.injEq,and_true]
    apply Prod.ext; exact Bool.eq_iff_iff.mpr (by simpa using a)
    exact Prod.ext b (Prod.ext (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans c)) f)

def saved (n k : Nat) := 4*k-3*n

theorem savings (n : Nat) (ks : List Nat) (w : Bool) :
    expense n false w (ks.map fun k => (k,Move.compact)) =
      expense n false w (ks.map fun k => (k,dropTrace n k true)) + (ks.map (saved n)).sum := by
  induction ks generalizing w with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,expense,expense,
      (drop_ok n k true).2,ih,cold_price]
    simp only [price,Move.active,saved]
    cases w <;> simp <;> omega

theorem exact_saving {x : World n} {d : Device n} (h : Correct x d) (ps : List (Batch n)) :
    onlinePaid false (fun _ _ => .compact) d ps =
      onlinePaid false (bounded (3*n/4)) d ps + ((widths x ps).map (saved n)).sum := by
  rw [bounded_eq]
  have e : onlinePaid false (chooseBatch true) d ps = _ :=
    online_expense h ps false (fun k => dropTrace n k true)
  rw [e]
  exact (online_expense h ps false (fun _ => .compact)).trans (savings _ _ _)

def emitted (ps : List (Batch n)) :=
  (ps.map fun p => (group (blank n) p).2.length).sum

theorem saved_le (x : World n) (ps : List (Batch n)) :
    ((widths x ps).map (saved n)).sum ≤ emitted ps := by
  induction ps generalizing x with
  | nil => simp [widths,emitted]
  | cons p ps ih =>
    have a := ih (submit x p)
    change _ ≤ (group (blank n) p).2.length + emitted ps
    rw [widths]
    split
    · omega
    · have h := (group_spec (clear_blank n) p).2.1.length_le_card
      simp only [List.length_map,Fintype.card_fin] at h
      rw [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ a
      change (group (blank n) p).2.length ≤ n at h
      simp only [width,saved]
      split <;> omega

theorem counted_loss {x : World n} {d : Device n} (h : Correct x d) (ps : List (Batch n)) :
    onlinePaid false (fun _ _ => .compact) d ps <
      onlinePaid false (bounded (3*n/4)) d ps + emitted ps + ps.length +
        3*(widths x ps).length + 2 := by
  rw [exact_saving h]
  have := saved_le x ps
  omega

def encode (s : Slots n) : List (Batch n) → List (Packet n)
  | [] => []
  | p::ps =>
    let z := produce s p
    z.2 :: encode z.1 ps

theorem covers_encode {s : Slots n} (ok : Clear s) (ps : List (Batch n)) :
    Covers ps (encode s ps) := by
  induction ps generalizing s with
  | nil => exact .nil
  | cons p ps ih =>
    rw [encode,produce_eq]
    exact .cons (by simp [pack,eq_blank ok]) (ih (group_spec ok p).1)

theorem encode_ok {x : World n} {d : Device n} (h : Correct x d) (ps : List (Batch n)) :
    let v := stream (lower cross) (3*n/4) d (encode d.scratch ps)
    Correct (ps.foldl submit x) v.1 ∧ v.2 = oracle x ps :=
  stream_ok h (covers_encode h.2.1 ps) _

end Incremental.Matching.Delay
