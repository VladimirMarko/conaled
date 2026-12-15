import Applications.Parallel.PrefixRank
import Examples.WordLocal

/-! Simulate list execution with a tree directory or from the source alone. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding

/-- The three flags on the two endpoints and the middle interval determine slot membership. -/
def slotsAt (d : Source) (b : Bool) : List Nat :=
  (if d.last = b then [d.middle+1] else []) ++
  (if b then (List.range d.middle).reverse.map Nat.succ else []) ++
  (if d.left = b ∨ d.right = b then [0] else [])

def direct (d : Source) : Nat → List Nat
  | 0 => slotsAt d true
  | 1 => slotsAt d false
  | k+2 => if k ≤ d.middle then [k+1] else []

theorem direct_exact (d : Source) (k j : Nat) :
    j ∈ direct d k ↔ ∃ c, (graph d.network)[j]? = some c ∧ Uses c k := by
  rw [← d.read_eq]
  cases j with
  | zero =>
    match k with
    | 0 | 1 | k+2 =>
      cases d with
      | mk m l r t =>
        cases l <;> cases r <;> simp [direct,slotsAt,Source.read,firstGate,Uses,source,slot]
  | succ j =>
    have mid : j+1 ∈ (List.range d.middle).reverse.map Nat.succ ↔ j < d.middle := by simp
    match k with
    | 0 | 1 | k+2 =>
      simp only [direct,slotsAt,Source.read]
      split_ifs <;> simp [Uses,nextGate,source,slot] <;> grind

structure Route (D : Type) where
  loadIndex : ∀ {n}, Network n → D
  patch : D → Source → Patch → D
  expose : D → Source → Nat → List Nat

def rankedRoute : Route Reverse.Index where
  loadIndex net := Reverse.build (graph net)
  patch d a p := Reverse.adjust d (a.rank p) (a.old p) ((a.apply p).old p)
  expose d _ := Reverse.users d

def directRoute : Route Unit where
  loadIndex _ := ()
  patch _ _ _ := ()
  expose _ := direct

variable {D M : Type}
/-- Exactness is required only for the old list witness.
An installed route need not retain a list for any bucket. -/
structure Sound (r : Route D) : Prop where
  init : ∀ a : Source,
    MatchesUsers (r.expose (r.loadIndex a.network) a) (directory (graph a.network))
  next : ∀ (d : D) (a : Source) (e : Users) (p : Patch),
    Exact (graph a.network) e → MatchesUsers (r.expose d a) e →
    MatchesUsers (r.expose (r.patch d a p) (a.apply p))
      (delta e (a.rank p) (a.old p) ((a.apply p).old p))

theorem ranked_sound : Sound rankedRoute :=
  ⟨fun _ => Reverse.build_spec _,fun _ _ _ _ _ h => Reverse.adjust_spec h _ _ _⟩

theorem direct_sound : Sound directRoute where
  init a k j := (direct_exact a k j).trans ((Ranked.exact (ranked a.network)) k j).symm
  next d a e p ex _ k j := by
    have hit := (a.apply p).old_eq p
    rw [Source.same_rank] at hit
    exact (direct_exact _ k j).trans (ex.delta (a.change p) (a.old_eq p) hit k j).symm

structure Device (M D : Type) where
  src : Source
  index : D
  table : Store M
  left : Measure M
  right : Measure M
  x : List Bool
  y : List Bool

variable [Monoid M] (r : Route D) (μ : Bool → M)

/-- Supply a ghost directory for simulation. Queries use only the other fields. -/
def Device.view (s : Device M D) (e : Users) : Compact M :=
  ⟨s.src,e,s.table,s.left,s.right,s.x,s.y⟩

def install (a : Source) (x y : List Bool) : Device M D :=
  let l := measureOf μ x
  let b := measureOf μ y
  let net := a.network
  ⟨a,r.loadIndex net,load (seeds l b) net,l,b,x,y⟩

structure Related (s : Device M D) (t : Compact M) : Prop where
  fields : s.view t.users = t
  users : MatchesUsers (r.expose s.index s.src) t.users

theorem install_related (sound : Sound r) (a : Source) (x y : List Bool) :
    Related r (install r μ a x y) (loadSource μ a x y) := ⟨rfl,sound.init a⟩

variable [DecidableEq M]
def modify (s : Device M D) (p : Patch) :=
  let b := s.src.apply p
  let d := r.patch s.index s.src p
  let i := s.src.rank p
  let u := Reader.run b.read (seeds s.left s.right) (r.expose d b) (b.middle+2-i) s.table [i]
  ({s with src := b,index := d,table := u.1},u.2)

def refresh (s : Device M D) (x y : List Bool) :=
  let l := measureOf μ x
  let b := measureOf μ y
  let f := r.expose s.index s.src
  let q := Reader.start f (changed s.left l) (changed s.right b)
  let u := Reader.run s.src.read (seeds l b) f (s.src.middle+2) s.table q.1
  ({s with left := l,right := b,x,y,table := u.1},u.2,q.2)

variable {r} {s : Device M D} {t : Compact M}

theorem Related.modify (h : Related r s t) (sound : Sound r) (ex : Exact (graph t.src.network) t.users)
    (p : Patch) :
    Related r (modify r s p).1 (t.edit p).1 ∧
    Reader.visits (modify r s p).2 = Reader.visits (t.edit p).2 := by
  obtain ⟨a,b,c,d,e,x,y⟩ := s
  obtain ⟨a',u,c',d',e',x',y'⟩ := t
  obtain ⟨fields,users⟩ := h
  cases fields
  have ok := sound.next b a u p ex users
  have sim := Reader.run_eq (a.apply p).read (seeds d e) ok
    ((a.apply p).middle+2-a.rank p) c [a.rank p] (by simp [Sorted])
  exact ⟨⟨by simp only [Chain.modify,Compact.edit,Compact.adjust,Device.view,sim.1],ok⟩,sim.2⟩

theorem Related.refresh (h : Related r s t) (x y : List Bool) :
    Related r (refresh r μ s x y).1 (rebind μ t x y).1 ∧
    Reader.visits (refresh r μ s x y).2.1 = Reader.visits (rebind μ t x y).2.1 := by
  obtain ⟨a,b,c,d,e,x₀,y₀⟩ := s
  obtain ⟨a',u,c',d',e',x',y'⟩ := t
  obtain ⟨fields,users⟩ := h
  cases fields
  dsimp only at users
  let l := measureOf μ x
  let w := measureOf μ y
  have start := Reader.start_eq users (changed d l) (changed e w)
  have sim := Reader.run_eq a.read (seeds l w) users (a.middle+2) c _
    (Reader.sorted (r.expose b a) (changed d l) (changed e w))
  rw [start] at sim
  simp only [Chain.refresh,rebind,show measureOf μ x = l from rfl,show measureOf μ y = w from rfl]
  exact ⟨⟨by simp only [Device.view,start,sim.1],users⟩,by rw [start];exact sim.2⟩

variable (r)
def dispatch (s : Device M D) : Action → Device M D
  | .input x y => (refresh r μ s x y).1
  | .patch a p => if a = s.src then (modify r s p).1 else s

variable {r μ}

theorem Related.history (h : Related r s t) (sound : Sound r) (c : Correct μ t) (es : List Action) :
    Related r (es.foldl (dispatch r μ) s) (es.foldl (step μ) t) := by
  induction es generalizing s t with
  | nil => exact h
  | cons a es ih =>
    simp only [List.foldl_cons]
    apply ih _ (c.history [a])
    cases a with
    | input x y => exact (h.refresh μ x y).1
    | patch d p =>
      have e : s.src = t.src := congrArg Compact.src h.fields
      by_cases eq : d = t.src
      · simpa [dispatch,step,Compact.request,e,eq] using (h.modify sound c.exact p).1
      · simpa [dispatch,step,Compact.request,e,eq] using h

open SquareKit.Author

theorem after_edits (sound : Sound r) (μ : Bool → M) (a : Source) (x y : List Bool)
    (es : List Action) (i : Nat) :
    let inputs := es.foldl follow (a,x,y)
    let z := (es.foldl (dispatch r μ) (install r μ a x y)).view (Search.PositiveTrie.empty [])
    let word := binaryValue (List Bool) List.append inputs.1.code inputs.2.1 inputs.2.2
    z.info = measureOf μ word ∧ (z.get i).1 = word[i]? ∧
      z.get i = ((bind inputs.1.code inputs.2.1 inputs.2.2).fresh μ).get i := by
  have h := (install_related r μ sound a x y).history sound (correct_loadSource μ a x y) es
  have u := answers μ a x y es i
  dsimp only at u
  rw [← h.fields] at u
  exact u

end StackMachine.Wiring.Incremental.Chain
