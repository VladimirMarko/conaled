import Applications.Progress.FanoutCapacity

/-! Signed demand for a consumer of two occurrences of a pure source.
A tick reads one occurrence. An emission may take many ticks. -/
namespace Progress.Demand
open Fanout Reader Sequence

variable {A B C E Q T : Type}

/-- The choice of reader precedes the reply. Later choices can depend on it. -/
structure Consumer (A B Q : Type) where
  ask : Q → Reader
  feed : Q → A → Option B × Q

def charge : Reader → Int
  | left => 1
  | right => -1

def paid (rate : Int) : Option B → Int
  | none => 0
  | some _ => rate

/-- After k emissions the signed pull difference is k * rate plus
a residual bounded by cap. Only the local transition law is required. -/
structure Bound (p : Consumer A B Q) (rate : Int) (cap : Nat) where
  inv : Q → Int → Prop
  limit : ∀ {q z}, inv q z → z.natAbs ≤ cap
  step : ∀ {q z}, inv q z → ∀ a, inv (p.feed q a).2
    (z + charge (p.ask q) - paid rate (p.feed q a).1)

def read (A : Type) (r : Reader) : Consumer A A Unit :=
  ⟨fun _ => r,fun _ a => (some a,())⟩

def leaf (A : Type) (r : Reader) : Bound (read A r) (charge r) 0 where
  inv _ z := z = 0
  limit := by simp
  step := by simp [read,paid]

def filterMap (p : Consumer A B Q) (f : B → Option C) : Consumer A C Q :=
  ⟨p.ask,fun q a => let y := p.feed q a; (y.1.bind f,y.2)⟩

variable {p : Consumer A B Q} {u : Consumer A C T} {m n : Int} {k l : Nat}

/-- On a balanced child any number of rejected outputs is safe. -/
def Bound.filterMap (h : Bound p 0 k) (f : B → Option C) :
    Bound (Demand.filterMap p f) 0 k where
  inv := h.inv
  limit := h.limit
  step := by
    intro q z hz a
    have zero {X : Type} (x : Option X) : paid 0 x = 0 := by cases x <;> rfl
    simpa [Demand.filterMap,zero] using h.step hz a

/-- The same left-first cursor discipline as StreamRefinement.zipWith.
A silent right transition keeps the left value. -/
def zip (p : Consumer A B Q) (u : Consumer A C T) (op : B → C → E) :
    Consumer A E (Cursor Q T B) where
  ask x := match x.held with
    | none => p.ask x.left
    | some _ => u.ask x.right
  feed x a := match x.held with
    | none =>
      let y := p.feed x.left a
      (none,⟨y.2,x.right,y.1⟩)
    | some b =>
      let y := u.feed x.right a
      (y.1.map (op b),⟨x.left,y.2,if y.1.isSome then none else some b⟩)

def Bound.zip (h : Bound p m k) (g : Bound u n l) (op : B → C → E) :
    Bound (Demand.zip p u op) (m+n) (k+l+m.natAbs) where
  inv x z := ∃ i j, h.inv x.left i ∧ g.inv x.right j ∧ z = i+j+paid m x.held
  limit := by
    rintro x z ⟨i,j,hi,hj,rfl⟩
    have a := h.limit hi
    have b := g.limit hj
    cases x.held <;> simp only [paid] <;> omega
  step := by
    rintro ⟨q,t,w⟩ z ⟨i,j,hi,hj,rfl⟩ a
    cases w with
    | none =>
      refine ⟨_,_,h.step hi a,hj,?_⟩
      simp [Demand.zip,paid]
      omega
    | some b =>
      refine ⟨_,_,hi,g.step hj a,?_⟩
      cases e : (u.feed t a).1 <;> simp [Demand.zip,e,paid] <;> omega

theorem Bound.zip_start (h : Bound p m k) (g : Bound u n l) (op : B → C → E)
    {q t} (hq : h.inv q 0) (ht : g.inv t 0) :
    (h.zip g op).inv ⟨q,t,none⟩ 0 := ⟨0,0,hq,ht,rfl⟩

/-- A selectivity contract for a nonzero rate. Keep the second of
each two emissions, ignoring silent ticks in the phase count. -/
def everySecond (p : Consumer A B Q) : Consumer A B (Q × Bool) where
  ask x := p.ask x.1
  feed x a :=
    let y := p.feed x.1 a
    (if x.2 then y.1 else none, y.2, if y.1.isSome then !x.2 else x.2)

def Bound.everySecond (h : Bound p m k) :
    Bound (Demand.everySecond p) (m+m) (k+m.natAbs) where
  inv x z := ∃ i, h.inv x.1 i ∧ z = i + if x.2 then m else 0
  limit := by
    rintro x z ⟨i,hi,rfl⟩
    have b := h.limit hi
    split <;> omega
  step := by
    rintro ⟨q,b⟩ z ⟨i,hi,rfl⟩ a
    refine ⟨_,h.step hi a,?_⟩
    cases b <;> cases e : (p.feed q a).1 <;> simp [Demand.everySecond,e,paid] <;> omega

end Progress.Demand
