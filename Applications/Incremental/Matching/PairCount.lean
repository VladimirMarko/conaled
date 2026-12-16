import Applications.Incremental.Matching.Frame

/-! Price selection by a count of successfully validated pairs. -/
namespace Incremental.Matching.Delay.Pairs
open Dijkstra.Store
variable {n : Nat}

/-- Validate a list in order. Increment the counter once per complete passing pair.
A rejection returns the completed work even though it needs no decision. -/
def audit {α : Type} (test : α → Bool) : List α → Bool × Nat
  | [] => (true,0)
  | [a] => (test a,0)
  | a::b::q =>
    if test a && test b then
      let z := audit test q
      (z.1,z.2+1)
    else (false,0)

def visits {α : Type} (test : α → Bool) : List α → Nat
  | [] => 0
  | a::q => if test a then visits test q + 1 else 1

theorem audit_spec {α : Type} (test : α → Bool) (q : List α) :
    (audit test q).1 = q.all test ∧
    2*(audit test q).2 ≤ visits test q ∧ visits test q ≤ q.length ∧
    (q.all test → (audit test q).2 = q.length/2 ∧ visits test q = q.length) := by
  induction q using audit.induct test with
  | case1 => simp [audit,visits]
  | case2 a => cases e : test a <;> simp [audit,visits,e]
  | case3 a b q h ih =>
    simp only [Bool.and_eq_true] at h
    simp [audit,visits,h.1,h.2,ih.1]
    by_cases g : q.all test = true
    · have := ih.2.2.2 g; omega
    · rw [List.all_eq_true] at g; simp [g]; omega
  | case4 a b q h =>
    cases ha : test a <;> cases hb : test b <;> simp [ha,hb,audit,visits] at *

/-- Even on failure the validator counts all complete pairs strictly before
the first failing row. The visit that failed is included in the check bill. -/
theorem audit_rejected {α : Type} (test : α → Bool) (q : List α)
    (rejected : (audit test q).1 = false) :
    (audit test q).2 = (visits test q - 1)/2 := by
  induction q using audit.induct test with
  | case1 => simp [audit] at rejected
  | case2 a => simp [audit,visits]
  | case3 a b q h ih =>
    simp only [Bool.and_eq_true] at h
    simp [audit,visits,h.1,h.2] at rejected ⊢
    have pos : 0 < visits test q := by
      cases q with
      | nil => simp [audit] at rejected
      | cons a q => simp [visits]; split <;> omega
    have := ih rejected
    omega
  | case4 a b q h =>
    cases ha : test a <;> cases hb : test b <;> simp [ha,hb,audit,visits] at *

def action (n k : Nat) : Nat := if n < 16 ∨ k/2 ≤ 3*n/8 then 4*k else 3*n

theorem rounded (n k : Nat) (h : k ≤ n) :
    let choice := action n k
    let fee := if n < 16 then 0 else k/2+3
    30*(21*k + 10 + choice + fee) ≤ 31*(21*k + 10 + min (4*k) (3*n) + 3) := by
  simp only [action]
  split_ifs <;> omega

theorem rejected (r g c i : Nat) (u : g ≤ r) (v : c ≤ g) (w : 2*i ≤ c) :
    30*(9*r+g+6*c+10+i) ≤ 31*(9*r+g+6*c+10) := by omega

def validKey (d : Device n) (a : Fin n × Counts) :=
  let c := (lookup d.index.rows a.1).1 + a.2
  decide (0 ≤ c.1 ∧ 0 ≤ c.2)

def receivePairs (e : Expr) (t : Nat) (d : Device n) (q : Batch n) : Device n × Output :=
  let a := audit (validKey d) q
  finishStep e (fromSize t a.2) d d.scratch q a.1

theorem receive_eq_packet (e : Expr) (t : Nat) (d : Device n) (q : Batch n) :
    receivePairs e t d q = receive e t d ⟨q,q.length/2⟩ := by
  have h := audit_spec (validKey d) q
  simp only [receivePairs]
  rw [h.1]
  by_cases hz : q.all (validKey d) = true
  · rw [(h.2.2.2 hz).1]
    rfl
  · change finishStep _ _ _ _ _ _ = finishStep e (fromSize t (q.length/2)) d d.scratch q (q.all (validKey d))
    simp [finishStep,hz]

def reader (e : Expr) (t : Nat) : Device n → Batch n → Device n × Output :=
  if n < 16 then execute e (fun _ _ => .compact) else receivePairs e t

def hint (n k : Nat) := if n < 16 then 0 else k/2

theorem reader_eq (e : Expr) (t : Nat) (d : Device n) (q : Batch n) :
    reader e t d q = receive e t d ⟨q,hint n q.length⟩ := by
  unfold reader hint
  split
  · have hz : (fromSize t 0 : Pick n) = fun _ _ => .compact := by funext; simp [fromSize]
    simp [receive,hz]
  · exact receive_eq_packet e t d q

def readAll (e : Expr) (t : Nat) (d : Device n) :
    List (Batch n) → Device n × List Output
  | [] => (d,[])
  | q::qs =>
    let z := reader e t d q
    let v := readAll e t z.1 qs
    (v.1,z.2::v.2)

theorem readAll_eq (e : Expr) (t : Nat) (d : Device n) (qs : List (Batch n)) :
    readAll e t d qs = stream e t d (qs.map fun q => ⟨q,hint n q.length⟩) := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih => simp only [readAll,reader_eq,List.map_cons,stream,ih]

def sendGroups (s : Slots n) : List (Batch n) → List (Batch n)
  | [] => []
  | p::ps =>
    let z := group s p
    z.2 :: sendGroups z.1 ps

theorem covers {s : Slots n} (ok : Clear s) (ps : List (Batch n)) :
    Covers ps ((sendGroups s ps).map fun q => ⟨q,hint n q.length⟩) := by
  induction ps generalizing s with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [sendGroups,List.map_cons]
    exact .cons (by simp [eq_blank ok]) (ih (group_spec ok p).1)

theorem delivered {x : World n} {d : Device n} (h : Correct x d) (ps : List (Batch n)) :
    let v := readAll (lower cross) (3*n/8) d (sendGroups d.scratch ps)
    Correct (ps.foldl submit x) v.1 ∧ v.2 = oracle x ps := by
  rw [readAll_eq]
  exact stream_ok h (covers h.2.1 ps) _

def invoice (d : Device n) (r : Nat) (q : Batch n) : Nat × Nat :=
  let a := audit (validKey d) q
  let c := visits (validKey d) q
  let k := q.length
  let common := 9*r+k+10+6*c
  if a.1 && !q.isEmpty then
    let total := common+5*k
    let chosen := if n < 16 then 4*k else (if a.2 ≤ 3*n/8 then 4*k else 3*n)+a.2+3
    (total+chosen,total+min (4*k) (3*n)+3)
  else (common+(if n < 16 then 0 else a.2),common)

theorem invoice_le (d : Device n) (r : Nat) (q : Batch n)
    (u : q.length ≤ r) (h : q.length ≤ n) :
    30*(invoice d r q).1 ≤ 31*(invoice d r q).2 := by
  have a := audit_spec (validKey d) q
  simp only [invoice]
  split
  · rename_i ok
    obtain ⟨cnt,c⟩ := a.2.2.2 (a.1 ▸ (Bool.and_eq_true _ _).mp ok |>.1)
    have b := rounded n q.length h
    simp only [action] at b
    rw [cnt,c]
    split_ifs at * <;> omega
  · have b := rejected _ _ _ _ u a.2.2.1 a.2.1
    simp only
    split <;> omega

def bills (d : Device n) : List (Batch n) → Nat × Nat
  | [] => (if n < 16 then 0 else 2,2)
  | p::ps =>
    let q := (group d.scratch p).2
    let here := invoice d p.length q
    let later := bills (reader (lower cross) (3*n/8) d q).1 ps
    (here.1+later.1,here.2+later.2)

theorem total_le (d : Device n) (ps : List (Batch n)) (setup : Nat) :
    30*(setup+(bills d ps).1) ≤ 31*(setup+(bills d ps).2) := by
  induction ps generalizing d with
  | nil => simp only [bills];split <;> omega
  | cons p ps ih =>
    let q := (group d.scratch p).2
    have size := (nodup_drain (Dijkstra.Store.accum (·+·) d.scratch p) p).length_le_card
    simp only [List.length_map,Fintype.card_fin] at size
    have x := invoice_le d p.length q (Frame.drain_le _ _) size
    have y := ih (reader (lower cross) (3*n/8) d q).1
    simp only [bills]
    change 30*(setup+((invoice d p.length q).1+_)) ≤ _
    unfold q at *
    omega

/-- Both active histories have n frames of raw length n. One frame per key
on the horizon amortizes setup. The comparator receives the exact size. -/
theorem obstruction (scan : Nat → Nat → Bool) (m : Nat) :
    ∃ n : Nat, let dense := 24*n*n+26*n+7
               let repeatBill := 9*n*n+42*n+7
               0 < n ∧
               if scan n n then
                 25*repeatBill < 24*(12*n*n+35*n+5) + repeatBill/(m+1)
               else
                 25*dense < 24*(25*n*n+23*n+5) + dense/(m+1) := by
  let n := 32*(m+1)
  refine ⟨n,by dsimp [n];omega,?_⟩
  have h : (210*n+56)*(m+1) ≤ 9*(n*n) := by
    have e : n*n = 32*(n*(m+1)) := by
      rw [show n*n = n*(32*(m+1)) from rfl,Nat.mul_left_comm]
    have := Nat.mul_le_mul_right (m+1) (show 1 ≤ n by dsimp [n];omega)
    rw [Nat.add_mul,Nat.mul_assoc 210]
    omega
  have step : 210*n+56 ≤ (9*(n*n))/(m+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m+1)).mpr h
  split
  · have a : 9*(n*n)/(m+1) ≤ (9*(n*n)+42*n+7)/(m+1) :=
      Nat.div_le_div_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    rw [Nat.mul_assoc 9,Nat.mul_assoc 12]
    omega
  · have a : 9*(n*n)/(m+1) ≤ (24*(n*n)+26*n+7)/(m+1) :=
      Nat.div_le_div_right (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 9 ≤ 24))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    rw [Nat.mul_assoc 24 n n,Nat.mul_assoc 25 n n]
    omega

end Incremental.Matching.Delay.Pairs
