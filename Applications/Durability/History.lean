import Applications.Durability.Publication

/-! Keep the answer chosen at first commit even if a later producer would
compute a different one. Requests identify the capture, not the answer.
One owner, local production, no outstanding request at the switch. -/
namespace Durability.Publication.History

variable {I V : Type}
abbrev Archive (I V : Type) := List (Record (I × V))

def request (e : Record (I × V)) : Record I :=
  ⟨e.session, e.id, e.payload.1⟩

def evaluate (f : I → V) (q : Record I) : Record (I × V) :=
  ⟨q.session, q.id, q.payload, f q.payload⟩

@[simp] theorem request_evaluate (f : I → V) (q : Record I) :
    request (evaluate f q) = q := rfl

theorem lookup_map {X Y : Type} (g : Record X → Record Y)
    (preserve : ∀ e, (g e).key = e.key) (h : List (Record X)) (k : Nat × Nat) :
    lookup k (h.map g) = (lookup k h).map g := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [List.map_cons, lookup, preserve]
    split <;> simp [ih]

theorem lookup_evaluate (f : I → V) (h : List (Record I)) (k : Nat × Nat) :
    lookup k (h.map (evaluate f)) = (lookup k h).map (evaluate f) :=
  lookup_map (evaluate f) (fun _ => rfl) h k

/-- Exact elimination of retained answers. The condition examines the
whole ordered archive, including entries hidden by duplicate keys. -/
def Compatible (f : I → V) (h : Archive I V) : Prop :=
  ∀ e ∈ h, e.payload.2 = f e.payload.1

theorem recover_iff (f : I → V) (h : Archive I V) :
    (h.map request).map (evaluate f) = h ↔ Compatible f h := by
  induction h with
  | nil => simp [Compatible]
  | cons e h ih =>
    rcases e with ⟨s,i,x,y⟩
    simp only [List.map_cons, List.cons.injEq, ih]
    simp [request, evaluate, Compatible, eq_comm]

variable [DecidableEq I] (f : I → V)

/-- A repeated key consults the stored request. A fresh key first
becomes visible on commit, including interruption before the reply. -/
def send (h : Archive I V) (q : Record I) (c : Cut) : Result (I × V) :=
  match lookup q.key h with
  | some old => ⟨if request old = q then .replayed else .conflict, h⟩
  | none =>
    match c with
    | .beforeCommit => ⟨.interrupted, h⟩
    | .beforeAck => ⟨.interrupted, h ++ [evaluate f q]⟩
    | .complete => ⟨.published, h ++ [evaluate f q]⟩

theorem project (h : Archive I V) (q : Record I) (c : Cut) :
    let t := send f h q c
    submit (h.map request) q c = ⟨t.status, t.history.map request⟩ := by
  dsimp only
  unfold send submit
  rw [lookup_map request (fun _ => rfl)]
  cases lookup q.key h with
  | some => rfl
  | none => cases c <;> simp

theorem continue_on (h : List (Record I)) (q : Record I) (c : Cut) :
    let t := submit h q c
    send f (h.map (evaluate f)) q c = ⟨t.status, t.history.map (evaluate f)⟩ := by
  dsimp only
  unfold send submit
  rw [lookup_evaluate]
  cases lookup q.key h with
  | some => rfl
  | none => cases c <;> simp

private theorem lookup_append {P : Type} {k : Nat × Nat} {h : List (Record P)}
    {e : Record P} (found : lookup k h = some e) (tail : List (Record P)) :
    lookup k (h ++ tail) = some e := by
  induction h with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.cons_append, lookup] at found ⊢
    split at found <;> simp_all

theorem keep {k : Nat × Nat} {h : Archive I V} {e : Record (I × V)}
    (found : lookup k h = some e) (q : Record I) (c : Cut) :
    lookup k (send f h q c).history = some e := by
  unfold send
  cases lookup q.key h with
  | some => exact found
  | none => cases c <;> first | exact found | exact lookup_append found _

def run {X : Type} (step : List (Record X) → Record I → Cut → Result X)
    (h : List (Record X)) : List (Record I × Cut) → List Status × List (Record X)
  | [] => ([], h)
  | (q,c) :: rest =>
    let t := step h q c
    let u := run step t.history rest
    (t.status :: u.1, u.2)

theorem keep_history {k : Nat × Nat} {h : Archive I V} {e : Record (I × V)}
    (found : lookup k h = some e) (qs : List (Record I × Cut)) :
    lookup k (run (send f) h qs).2 = some e := by
  induction qs generalizing h with
  | nil => exact found
  | cons q _ ih => exact ih (keep f found q.1 q.2)

theorem project_history (h : Archive I V) (qs : List (Record I × Cut)) :
    let t := run (send f) h qs
    run submit (h.map request) qs = (t.1, t.2.map request) := by
  induction qs generalizing h with
  | nil => rfl
  | cons q _ ih =>
    rcases q with ⟨q,c⟩
    simp only [run, project f, ih]

theorem resume {h : Archive I V} (ok : Compatible f h) (qs : List (Record I × Cut)) :
    let t := run submit (h.map request) qs
    run (send f) h qs = (t.1, t.2.map (evaluate f)) := by
  suffices ∀ j : List (Record I), run (send f) (j.map (evaluate f)) qs =
      ((run submit j qs).1, (run submit j qs).2.map (evaluate f)) by
    simpa only [(recover_iff f h).mpr ok] using this (h.map request)
  intro j
  induction qs generalizing j with
  | nil => rfl
  | cons q _ ih =>
    rcases q with ⟨q,c⟩
    simp only [run, continue_on, ih]

variable {W : Type}

/-- Interpret another answer representation. Historical answers can differ
from fresh ones. Only the fresh production rule must commute. -/
theorem interpret (g : I → W) (decode : Record (I × W) → Record (I × V))
    (same : ∀ e, request (decode e) = request e)
    (fresh : ∀ q, decode (evaluate g q) = evaluate f q)
    (h : Archive I W) (qs : List (Record I × Cut)) :
    let t := run (send g) h qs
    run (send f) (h.map decode) qs = (t.1, t.2.map decode) := by
  have key (e) : (decode e).key = e.key := congrArg Record.key (same e)
  have one (a : Archive I W) (q : Record I) (c : Cut) :
      let t := send g a q c
      send f (a.map decode) q c = ⟨t.status, t.history.map decode⟩ := by
    dsimp only
    unfold send
    rw [lookup_map decode key]
    cases lookup q.key a with
    | some => simp [same]
    | none => cases c <;> simp [fresh]
  induction qs generalizing h with
  | nil => rfl
  | cons pair _ ih =>
    rcases pair with ⟨q,c⟩
    simp only [run, one, ih]

end Durability.Publication.History
