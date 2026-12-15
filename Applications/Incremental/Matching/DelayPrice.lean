import Applications.Incremental.Matching.Delay

/-! The two possible continuation costs are indexed by the validity flag. -/
namespace Incremental.Matching.Delay
open Dijkstra.Store VectorSum
variable {n : Nat}

/-- False allows only scans on the path to cold storage. True also
allows a fused direct count update. -/
def Allowed (extra : Bool) (m : Move) : Prop := m = .compact → extra = true

def price (n k : Nat) (w : Bool) (m : Move) :=
  (match m with
  | .keep => if w then 10*k else 12*n
  | .scan => 3*n
  | .compact => 4*k) + (w != m.active).toNat

def finish (n : Nat) (demand w : Bool) := if demand && !w then 10*n+1 else 0

def expense (n : Nat) (demand : Bool) : Bool → List (Nat × Move) → Nat
  | w, [] => finish n demand w
  | w,(k,m)::ps => price n k w m + expense n demand m.active ps

def dropTrace (n k : Nat) (extra : Bool) :=
  if extra && decide (4*k ≤ 3*n) then Move.compact else Move.scan

theorem drop_ok (n k : Nat) (extra : Bool) :
    Allowed extra (dropTrace n k extra) ∧ (dropTrace n k extra).active = false := by
  unfold dropTrace
  split
  · rename_i h;exact ⟨fun _ => (Bool.and_eq_true_iff.mp h).1,rfl⟩
  · exact ⟨by simp [Allowed],rfl⟩

theorem drop_le (n k : Nat) {extra : Bool} (w : Bool) {m : Move} (ok : Allowed extra m)
    (out : m.active = false) : price n k w (dropTrace n k extra) ≤ price n k w m := by
  unfold dropTrace
  cases m <;> simp [Allowed,Move.active] at ok out
  · split <;> simp_all [price,Move.active]
  · cases extra <;> simp_all
    split <;> simp_all [price,Move.active]
    omega

structure Rates where
  warm : Nat
  cold : Nat

def Rates.get (b : Rates) (w : Bool) := if w then b.warm else b.cold

def line (n k : Nat) (extra : Bool) (b : Rates) (w : Bool) :=
  min (price n k w .keep + b.warm) (price n k w (dropTrace n k extra) + b.cold)

def optimum (n : Nat) (extra demand : Bool) : List Nat → Rates
  | [] => ⟨finish n demand true,finish n demand false⟩
  | k::ks =>
    let next := line n k extra (optimum n extra demand ks)
    ⟨next true,next false⟩

theorem recurrence (n k : Nat) (extra demand : Bool) (w : Bool) (ks : List Nat) :
    (optimum n extra demand (k::ks)).get w = line n k extra (optimum n extra demand ks) w := by
  cases w <;> rfl

def Schedule (extra : Bool) (ks : List Nat) (ps : List (Nat × Move)) :=
  ps.map Prod.fst = ks ∧ ∀ p ∈ ps, Allowed extra p.2

theorem optimal (n : Nat) (extra demand : Bool) (w : Bool) (ks : List Nat) :
    IsLeast {z | ∃ ps, Schedule extra ks ps ∧ expense n demand w ps = z}
      ((optimum n extra demand ks).get w) := by
  induction ks generalizing w with
  | nil =>
    constructor
    · exact ⟨[],by simp [Schedule],by cases w <;> rfl⟩
    · rintro z ⟨ps,⟨e,_⟩,rfl⟩
      simp at e
      cases e; cases w <;> exact le_rfl
  | cons k ks ih =>
    rw [recurrence]
    let b := optimum n extra demand ks
    let d := dropTrace n k extra
    constructor
    · rcases min_choice (price n k w .keep + b.warm) (price n k w d + b.cold) with l|l
      · obtain ⟨ps,⟨e,h⟩,c⟩ := (ih true).1
        exact ⟨(k,.keep)::ps,⟨by simp [e],by rw [List.forall_mem_cons]; exact ⟨by simp [Allowed],h⟩⟩,by
          change price n k w .keep + expense n demand true ps = _
          rw [c]; exact l.symm⟩
      · obtain ⟨ps,⟨e,h⟩,c⟩ := (ih false).1
        refine ⟨(k,d)::ps,⟨by simp [e],?_⟩,?_⟩
        · rw [List.forall_mem_cons]; exact ⟨(drop_ok n k extra).1,h⟩
        · rw [expense,show d.active = false from (drop_ok n k extra).2,c]
          exact l.symm
    · rintro _ ⟨(_|⟨⟨j,m⟩,ps⟩),⟨e,h⟩,rfl⟩
      · contradiction
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have a : Allowed extra m := h _ (by exact List.mem_cons_self)
      have s := (ih m.active).2 ⟨ps,⟨e,fun p hp => h p (.tail _ hp)⟩,rfl⟩
      rw [expense,line]
      cases out : m.active with
      | false =>
        rw [out] at s
        exact (min_le_right _ _).trans (Nat.add_le_add (drop_le n j w a out) s)
      | true =>
        have : m = .keep := by cases m <;> simp_all [Move.active]
        rw [out] at s
        subst m
        exact (min_le_left _ _).trans (Nat.add_le_add_left s _)

theorem cold_price (n k : Nat) (w : Bool) :
    price n k w (dropTrace n k true) = min (4*k) (3*n) + w.toNat := by
  unfold dropTrace
  cases w <;> split <;> simp_all [price,Move.active] <;> omega

theorem no_trace (n : Nat) {ks : List Nat} (pos : ∀ k ∈ ks, 0 < k) :
    let b := optimum n true false ks
    let c := (ks.map fun k => min (4*k) (3*n)).sum
    b.cold = c ∧ b.warm = c + (!ks.isEmpty).toNat := by
  induction ks with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    have p := pos k (by simp)
    obtain ⟨e,h⟩ := ih (fun j m => pos j (.tail _ m))
    simp only [optimum,line,cold_price,List.map_cons,List.sum_cons,e,h,List.isEmpty_cons]
    simp [price,Move.active]
    omega

private theorem fork :
    (optimum 64 false false [20,64]).warm = 385 ∧
    (optimum 64 false false [20,1]).warm = 210 ∧
    (optimum 64 true false [20,64]).warm = 273 ∧
    (optimum 64 true false [20,1]).warm = 85 := by decide +kernel

theorem online_min (n : Nat) (w : Bool) {ks : List Nat} (pos : ∀ k ∈ ks, 0 < k) :
    expense n false w (ks.map fun k => (k,dropTrace n k true)) =
      (optimum n true false ks).get w := by
  induction ks generalizing w with
  | nil => cases w <;> rfl
  | cons k ks ih =>
    have p : ∀ j ∈ ks, 0 < j := fun j m => pos j (.tail _ m)
    rw [List.map_cons,expense,ih _ p,(drop_ok n k true).2,cold_price]
    cases w <;> simp [Rates.get,(no_trace n p).1,(no_trace n pos).1,(no_trace n pos).2]
    omega

theorem greedy_loss (r : Nat) :
    expense 64 false false (List.replicate (r+1) (1,Move.scan)) = 192*(r+1) ∧
    (optimum 64 false false (List.replicate (r+1) 1)).cold ≤ 769+10*r := by
  constructor
  · induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ,expense]
      change 192 + expense 64 false false _ = _
      rw [ih]
      omega
  · let ps := List.replicate r (1,Move.keep)
    have sch : Schedule false (List.replicate (r+1) 1) ((1,Move.keep)::ps) := by
      simp [Schedule,ps,List.replicate_succ,Allowed]
    have key : expense 64 false true ps = 10*r := by
      unfold ps
      clear sch ps
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [List.replicate_succ,expense]
        change 10 + expense 64 false true _ = _
        rw [ih]
        omega
    refine (optimal 64 false false false _).2 ⟨_,sch,?_⟩
    change 769 + expense 64 false true ps = _
    rw [key]

end Incremental.Matching.Delay
