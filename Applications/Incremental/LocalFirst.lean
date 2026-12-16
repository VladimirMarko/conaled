import Applications.Incremental.Ordered.Reweight
import Applications.Incremental.SupportHint
import Applications.Incremental.Ordered.Edit

/-! Relative first hits for two factors of visibility. The retained factor
filters events at preparation, the other is checked at query time. -/

namespace Incremental.Postings.LocalFirst
open Ordered Sequences.OrderedSummary Support
variable {A K : Type}

structure First (K : Type) where
  width : Nat
  event : Option (Nat × K)

def atOrigin (n : Nat) (e : Option (Nat × K)) := e.map (fun p => (n+p.1,p.2))

def combine (x y : First K) : First K :=
  ⟨x.width+y.width,x.event <|> atOrigin x.width y.event⟩

instance : Mul (First K) := ⟨combine⟩
instance : One (First K) := ⟨⟨0,none⟩⟩
instance : Monoid (First K) where
  one_mul x := by rcases x with ⟨w,_|e⟩ <;> simp [HMul.hMul,Mul.mul,OfNat.ofNat,One.one,combine,atOrigin]
  mul_one x := by rcases x with ⟨w,_|e⟩ <;> simp [HMul.hMul,Mul.mul,OfNat.ofNat,One.one,combine,atOrigin]
  mul_assoc x y z := by
    rcases x with ⟨a,_|i⟩ <;> rcases y with ⟨b,_|j⟩ <;> rcases z with ⟨c,_|k⟩ <;>
      simp [HMul.hMul,Mul.mul,combine,atOrigin,Nat.add_assoc]

def weight (m : Format A K) (v : K → Bool) (x : A) : First K :=
  ⟨m.width x, ((m.key x).filter v).map (0,·)⟩

theorem summary_eq (m : Format A K) (v : K → Bool) (xs : List A) (n : Nat) :
    let a := Sequences.OrderedSummary.summary (weight m v) xs
    a.width = m.size xs ∧ atOrigin n a.event = scan 0 v m n xs := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have e : Sequences.OrderedSummary.summary (weight m v) (x::xs) =
        combine (weight m v x) (Sequences.OrderedSummary.summary (weight m v) xs) := by
      rw [show x::xs = [x] ++ xs from rfl,summary_append,summary_singleton];rfl
    obtain ⟨w,h⟩ := ih (n+m.width x)
    simp only [e,combine,weight,w,Format.size,scan,← h]
    cases (m.key x).filter v <;> cases (Sequences.OrderedSummary.summary (weight m v) xs).event <;>
      simp [atOrigin,Nat.add_assoc]

theorem check_first (m : Format A K) {w v f : K → Bool} (cover : ∀ k, v k = (w k && f k))
    (k n : Nat) (xs : List A) :
    shortcut f k (scan 0 w m n xs) (fun _ => scan k v m n xs) = scan k v m n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases e : m.key x with
    | none => simpa only [scan,e,Option.filter_none] using ih (n+m.width x)
    | some a =>
      have := cover a
      specialize ih (n+m.width x)
      cases h : f a <;> cases g : w a <;> by_cases ok : k ≤ n <;>
        simp [scan,e,Option.filter,cover,h,g,ok,shortcut] at * <;> assumption

theorem past (m : Format A K) (v : K → Bool) {k n : Nat} {xs : List A}
    (h : n + m.size xs ≤ k) : scan k v m n xs = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [Format.size,← Nat.add_assoc] at h
    have lt : ¬ k ≤ n := by unfold Format.width at h; omega
    rw [scan,ih h]
    cases (m.key x).filter v <;> simp [lt]

def queryWith {M : Type} [Monoid M] (read : M → First K) (f : K → Bool) (k n : Nat) : Segment A M → Option (Nat × K)
  | .empty => none
  | .leaf _ p => if k ≤ n then ((read p).event.filter (fun e => f e.2)).map (n,·.2) else none
  | .node _ p l r =>
    if n + (read p).width ≤ k then none else
    shortcut f k (atOrigin n (read p).event) fun _ =>
      queryWith read f k n l <|> queryWith read f k (n+(read l.effect).width) r

abbrev query (f : K → Bool) (k n : Nat) (u : Segment A (First K)) :=
  queryWith id f k n u

theorem query_eq {m : Format A K} {w v f : K → Bool} (cover : ∀ k, v k = (w k && f k))
    {u : Segment A (First K)} {xs : List A} (h : u.Represents (weight m w) xs) (k n : Nat) :
    query f k n u = scan k v m n xs := by
  induction h generalizing n with
  | empty => rfl
  | leaf x =>
    cases e : m.key x with
    | none => simp [query,queryWith,weight,scan,e]
    | some a =>
      cases hw : w a <;> cases hf : f a <;> by_cases ok : k ≤ n <;>
        simp [query,queryWith,weight,e,scan,Option.filter,cover,hw,hf,ok]
  | @join l r xs ys hl hr il ir =>
    have a := summary_eq m w (xs++ys) n
    rw [← (Segment.Represents.join hl hr).effect_eq] at a
    have b := (summary_eq m w xs n).1
    rw [← hl.effect_eq] at b
    change (if n + (l.join r).effect.width ≤ k then none else
      shortcut f k (atOrigin n (l.join r).effect.event) fun _ =>
        query f k n l <|> query f k (n+l.effect.width) r) = _
    rw [a.1,a.2,il,ir,b,←scan_append]
    split
    · exact (past m v (by assumption)).symm
    · exact check_first m cover k n _

theorem queryWith_eq {M : Type} [Monoid M] (m : Format A K) (read : M →* First K) {f : A → M} {w v g : K → Bool}
    (point : ∀ a, read (f a) = weight m w a)
    (cover : ∀ k, v k = (w k && g k)) {t : Segment A M} {xs : List A}
    (h : t.Represents f xs) (k n : Nat) :
    queryWith read g k n t = scan k v m n xs := by
  refine Eq.trans ?_ (LocalFirst.query_eq cover (h.project read point) k n)
  clear h
  induction t generalizing n with
  | empty | leaf => rfl
  | node i v l r il ir =>
    simp only [Segment.project,LocalFirst.query,queryWith,Segment.project_effect,id]
    unfold LocalFirst.query at il ir
    rw [il,ir]

abbrev Index (A K : Type) := Segment A (First K)

def refresh (m : Format A K) (v : K → Bool) : Index A K → Index A K
  | .empty => .empty
  | .leaf x _ => .leaf x (weight m v x)
  | .node _ _ l r => (refresh m v l).join (refresh m v r)

theorem refresh_ok {m : Format A K} {v : K → Bool}
    {t : Index A K} {xs : List A} (h : t.Represents (weight m v) xs) (w : K → Bool) :
    (refresh m w t).Represents (weight m w) xs := by
  induction h with
  | empty => exact .empty
  | leaf x => exact .leaf x
  | join _ _ il ir => exact .join il ir

inductive Edit (A K : Type)
  | set (i : Nat) (x : A)
  | append (ys : List A)
  | bind (v : K → Bool)

abbrev Input (A K : Type) := List A × (K → Bool)

def change (x : Input A K) : Edit A K → Input A K
  | .set i y => (x.1.set i y,x.2)
  | .append ys => (x.1 ++ ys,x.2)
  | .bind v => (x.1,v)

def keep (live : Bool) (v : K → Bool) : K → Bool := if live then v else fun _ => true

def test (live : Bool) (v : K → Bool) : K → Bool := if live then fun _ => true else v

variable (m : Format A K) (live : Bool)
abbrev State (A K : Type) := Index A K × (K → Bool)

def update (s : State A K) : Edit A K → State A K
  | .set i x => ((s.1.replace (weight m (keep live s.2)) x i).tree,s.2)
  | .append ys => (s.1.join (Segment.prepare (weight m (keep live s.2)) ys),s.2)
  | .bind v => (if live then refresh m v s.1 else s.1,v)

def Correct (s : State A K) (x : Input A K) :=
  s.2 = x.2 ∧ s.1.Represents (weight m (keep live x.2)) x.1

theorem preserve {s : State A K} {x : Input A K} (h : Correct m live s x) (e : Edit A K) :
    Correct m live (update m live s e) (change x e) := by
  cases e with
  | set i y =>
    simp only [Correct,update,change,h.1,true_and]
    exact (h.2.replace y i).1
  | append ys =>
    simp only [Correct,update,change,h.1,true_and]
    exact .join h.2 (Segment.prepare_spec _ _).1
  | bind v =>
    cases live
    · exact ⟨rfl,h.2⟩
    · exact ⟨rfl,refresh_ok h.2 v⟩

def build (x : Input A K) : State A K :=
  (Segment.prepare (weight m (keep live x.2)) x.1,x.2)

theorem history (x : Input A K) (es : List (Edit A K)) (k n : Nat) :
    let s := es.foldl (update m live) (build m live x)
    let y := es.foldl change x
    query (test live s.2) k n s.1 = scan k y.2 m n y.1 := by
  suffices ∀ s x, Correct m live s x →
      Correct m live (es.foldl (update m live) s) (es.foldl change x) by
    have g := this (build m live x) x ⟨rfl,(Segment.prepare_spec _ _).1⟩
    apply query_eq _ g.2
    intro i
    rw [g.1]
    cases live <;> simp [test,keep]
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih => exact fun _ _ h => ih _ _ (preserve m live h e)

end Incremental.Postings.LocalFirst
