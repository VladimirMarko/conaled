import Examples.PacketReplay

/-! Two consumers need the successor phase and its selected answer. -/
namespace PacketSharing
open PacketReplay GrammarTable

abbrev Key := Fin 8
abbrev Reply := Nat × Answer
abbrev Classifier := Key → Reply

inductive Plan where
  | recompute
  | bound
  | closure
  | table
  deriving DecidableEq, Repr

@[noinline] def classify (x : Image Answer) (k : Key) : Reply :=
  let s := lookup x.rows (k.val / 2) (k.val % 2 == 1)
  (s,read x none s)

@[noinline] def phaseAt (x : Image Answer) (k : Key) := (classify x k).1
@[noinline] def answerAt (x : Image Answer) (k : Key) := (classify x k).2

@[noinline] def first (f : Classifier) (k : Key) := (f k).1
@[noinline] def second (f : Classifier) (k : Key) := (f k).2

@[noinline] def store (f : Classifier) : Vector Reply 8 := Vector.ofFn f

def prepare (x : Image Answer) : Plan → Classifier
  | .recompute => fun k => (phaseAt x k,answerAt x k)
  | .bound => fun k => let r := classify x k; (r.1,r.2)
  | .closure => let f := classify x; fun k => (first f k,second f k)
  | .table => let t := store (classify x); t.get

theorem same (x : Image Answer) (p : Plan) : prepare x p = classify x := by
  funext k
  cases p with
  | table => simp [prepare,store,Vector.get]; rfl
  | _ => rfl

@[noinline] def delayed (x : Image Answer) (p : Plan) (ks : List Key) :=
  ks.map (prepare x p)

@[noinline] def fetch (t : Vector Reply 8) (ks : List Key) := ks.map t.get

@[noinline] def both (f : Classifier) (ks : List Key) :=
  ks.map fun k => (first f k,second f k)

@[noinline] def report (x : Image Answer) (p : Plan) (ks : List Key) :=
  match p with
  | .table => fetch (store (classify x)) ks
  | .closure => both (classify x) ks
  | _ => delayed x p ks

theorem correct (x : Image Answer) (p : Plan) (ks : List Key) :
    report x p ks = ks.map (classify x) := by
  have h : report x p ks = delayed x p ks := by cases p <;> rfl
  rw [h,delayed,same]

/-- An alternative tabulation with observable array updates in generated C. -/
@[noinline] def byMap (f : Classifier) := (Vector.finRange 8).map f

theorem same_table (f : Classifier) : byMap f = store f := by
  apply Vector.ext
  intro i hi
  simp [byMap,store]

end PacketSharing
