import Bound
namespace Ordered
open ScopedFamily StackMachine.Wiring

/-- Newest local first, followed by both external slots. -/
def capture : (n : Nat) → (Slot n → Ref) → List Ref
  | 0, u => [u false, u true]
  | n+1, u => u none :: capture n (fun i => u (some i))

theorem inject (n : Nat) {u v : Slot n → Ref} (e : capture n u = capture n v) : u = v := by
  induction n with
  | zero =>
    simp only [capture, List.cons.injEq] at e
    funext i
    change Bool at i
    cases i
    · exact e.1
    · exact e.2.1
  | succ n ih =>
    rw [capture,capture,List.cons.injEq] at e
    funext i
    change Option _ at i
    cases i with
    | none => exact e.1
    | some j => exact congrFun (ih e.2) j

abbrev Book := Nat → (Σ n, ScopedFamily.Tree n)

structure Entry where
  row : Nat
  args : List Ref
  out : Ref

structure State where
  plan : StackMachine.Wiring.Plan := start
  entries : List Entry := []
  hits : Nat := 0
  scans : Nat := 0
  cells : Nat := 0
  captured : Nat := 0

abbrev Job (n : Nat) := (Slot n → Ref) → State → State × Ref

variable {A : Type} (f : Nat → A) (z : A) (op : A → A → A)
abbrev At := Holds f z op

def Ext (w v : StackMachine.Wiring.Plan) := ∀ {i a}, At f z op w i a → At f z op v i a

def Valid (book : Book) (w : StackMachine.Wiring.Plan) (e : Entry) : Prop :=
  ∃ (n : Nat) (t : ScopedFamily.Tree n) (u : Slot n → Ref) (v : Slot n → A),
    book e.row = ⟨n,t⟩ ∧ e.args = capture n u ∧
    (∀ i, At f z op w (u i) (v i)) ∧ At f z op w e.out (t.read action op v)

def Good (book : Book) (s : State) := ∀ e ∈ s.entries, Valid f z op book s.plan e

theorem Valid.move {w w' : StackMachine.Wiring.Plan} {book : Book} {e : Entry}
    (g : Valid f z op book w e) (h : Ext f z op w w') : Valid f z op book w' e := by
  obtain ⟨n,t,u,v,a,b,c,d⟩ := g
  exact ⟨n,t,u,v,a,b,fun i => h (c i),h d⟩

theorem Valid.hit {book : Book} {w : StackMachine.Wiring.Plan} {e : Entry} {t : ScopedFamily.Tree n}
    (g : Valid f z op book w e) (key : book e.row = ⟨n,t⟩)
    {u : Slot n → Ref} {v : Slot n → A} (args : e.args = capture n u)
    (env : ∀ i, At f z op w (u i) (v i)) :
    At f z op w e.out (t.read action op v) := by
  obtain ⟨k,r,x,y,a,b,c,d⟩ := g
  rw [key] at a
  cases a
  have eq := inject _ (b.symm.trans args)
  subst x
  have ev : y = v := funext fun i => (c i).2.symm.trans (env i).2
  subst y
  exact d

def Sound (book : Book) (t : ScopedFamily.Tree n) (j : Job n) :=
  ∀ (s : State) (u : Slot n → Ref) (v : Slot n → A),
    Good f z op book s → (∀ i, At f z op s.plan (u i) (v i)) →
    Good f z op book (j u s).1 ∧ Ext f z op s.plan (j u s).1.plan ∧
    At f z op (j u s).1.plan (j u s).2 (t.read action op v)

structure Probe where
  found : Option Entry := none
  scans : Nat := 0
  cells : Nat := 0

/-- Count every row visited and charge a full tuple for each matching row,
including mismatches that may short-circuit. -/
def find (id : Nat) (args : List Ref) : List Entry → Probe
  | [] => {}
  | e :: rest =>
    if e.row = id ∧ e.args = args then ⟨some e,1,args.length⟩
    else
      let p := find id args rest
      { p with scans := p.scans + 1, cells := p.cells + if e.row = id then args.length else 0 }

theorem found {id : Nat} {args : List Ref} {es : List Entry} {e : Entry}
    (h : (find id args es).found = some e) : e ∈ es ∧ e.row = id ∧ e.args = args := by
  induction es with
  | nil => cases h
  | cons a rest ih =>
    rw [find] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self,by assumption⟩
    · have m := ih h
      exact ⟨List.mem_cons_of_mem _ m.1,m.2⟩

def memo (id : Nat) (j : Job n) : Job n := fun u s =>
  let args := capture n u
  let p := find id args s.entries
  let a := { s with scans := s.scans + p.scans, cells := s.cells + p.cells, captured := s.captured + (n+2) }
  match p.found with
  | some e => ({ a with hits := a.hits+1 }, e.out)
  | none =>
    let (b,r) := j u a
    ({ b with entries := ⟨id,args,r⟩ :: b.entries },r)

theorem Sound.memoize {book : Book} {t : ScopedFamily.Tree n} {j : Job n}
    (h : Sound f z op book t j) (id : Nat) (k : book id = ⟨n,t⟩) :
    Sound f z op book t (memo id j) := by
  intro s u v g env
  let p := find id (capture n u) s.entries
  let a := { s with scans := s.scans + p.scans, cells := s.cells + p.cells, captured := s.captured + (n+2) }
  simp only [memo]
  split
  next e he =>
    obtain ⟨m,r,c⟩ := found he
    rw [← r] at k
    exact ⟨g,fun h => h,Valid.hit f z op (g e m) k c env⟩
  next =>
    obtain ⟨good,ext,res⟩ := h a u v g env
    refine ⟨?_,ext,res⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨n,t,u,v,k,rfl,fun i => ext (env i),res⟩
    · exact good e mem

def gateStep (s : State) (a b : Ref) : State × Ref :=
  let (w,i) := add s.plan a b
  ({ s with plan := w },i)

theorem gate_sound {book : Book} {s : State} {a b : Ref} {x y : A}
    (g : Good f z op book s) (l : At f z op s.plan a x) (r : At f z op s.plan b y) :
    Good f z op book (gateStep s a b).1 ∧ Ext f z op s.plan (gateStep s a b).1.plan ∧
    At f z op (gateStep s a b).1.plan (gateStep s a b).2 (op x y) := by
  have ext : Ext f z op s.plan (gateStep s a b).1.plan := fun h => persists f z op a b h
  refine ⟨fun e m => Valid.move f z op (g e m) ext,ext,?_⟩
  rw [← l.2, ← r.2]
  exact result f z op _ _ _

def pair (j k : Job n) : Job n := fun u s =>
  let (a,l) := j u s
  let (b,r) := k u a
  gateStep b l r

def localJob (j : Job n) (k : Job (n+1)) : Job n := fun u s =>
  let (a,x) := j u s
  let (b,y) := gateStep a x x
  let (c,t) := k (extend u y) b
  k (extend u t) c

variable {book : Book} {t r : ScopedFamily.Tree n} {j k : Job n}

theorem pair_sound (l : Sound f z op book t j) (h : Sound f z op book r k) :
    Sound f z op book (.cat t r) (pair j k) := by
  intro s u v g env
  obtain ⟨ga,ea,la⟩ := l s u v g env
  obtain ⟨gb,eb,rb⟩ := h _ u v ga (fun i => ea (env i))
  obtain ⟨gc,ec,out⟩ := gate_sound f z op gb (eb la) rb
  exact ⟨gc,fun m => ec (eb (ea m)),out⟩

theorem extend_env {w : StackMachine.Wiring.Plan} {u : Slot n → Ref} {v : Slot n → A}
    {a : Ref} {x : A} (env : ∀ i, At f z op w (u i) (v i)) (h : At f z op w a x) :
    ∀ i, At f z op w (extend u a i) (extend v x i) := by
  intro i
  change Option _ at i
  cases i with
  | none => exact h
  | some i => exact env i

theorem local_sound {b : ScopedFamily.Tree (n+1)} {body : Job (n+1)}
    (l : Sound f z op book t j) (h : Sound f z op book b body) :
    Sound f z op book (.bind t b) (localJob j body) := by
  intro s u v g env
  obtain ⟨ga,ea,la⟩ := l s u v g env
  obtain ⟨gb,eb,rb⟩ := gate_sound f z op ga la la
  obtain ⟨gc,ec,rc⟩ := h _ _ _ gb (extend_env f z op (fun i => eb (ea (env i))) rb)
  obtain ⟨gd,ed,rd⟩ := h _ _ _ gc (extend_env f z op (fun i => ec (eb (ea (env i)))) rc)
  exact ⟨gd,fun m => ed (ec (eb (ea m))),rd⟩
