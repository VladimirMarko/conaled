import SquareKit.FiniteGeneration

/-! Construct membership trees for finite generation. Explicit lists choose
a search order, with duplicates allowed. The closure itself is unchanged. -/
namespace SquareKit.FiniteGeneration
variable {O X : Type} {arity : O → Nat}

structure Enumeration (X : Type) where
  values : List X
  complete : ∀ x, x ∈ values

def Enumeration.tuples (xs : Enumeration X) : (n : Nat) → List (Fin n → X)
  | 0 => [Fin.elim0]
  | n+1 => xs.values.flatMap fun x => (xs.tuples n).map (Fin.cons x)

theorem Enumeration.mem_tuples (xs : Enumeration X) (n : Nat) (v : Fin n → X) :
    v ∈ xs.tuples n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v 0,xs.complete _,List.mem_map.mpr ⟨Fin.tail v,ih _,?_⟩⟩
    exact funext (Fin.cases rfl (fun _ => rfl))

private def select {α : Type} (p : α → Prop) [DecidablePred p] :
    (xs : List α) → (∃ x ∈ xs, p x) → {x // p x ∧ x ∈ xs}
  | [], h => False.elim (by simp at h)
  | a::xs, h =>
    if ha : p a then ⟨a,ha,List.mem_cons_self⟩ else
      let x := select p xs (by simpa [ha] using h)
      ⟨x.val,x.property.1,List.mem_cons_of_mem _ x.property.2⟩

variable [DecidableEq X]

def Enumeration.restrict (xs : Enumeration X) (s : Finset X) : Enumeration ↥s where
  values := xs.values.filterMap fun x => if h : x ∈ s then some ⟨x,h⟩ else none
  complete x := List.mem_filterMap.mpr ⟨x,xs.complete _,by simp [x.property]⟩

abbrev Step (O X : Type) (arity : O → Nat) := (o : O) × (Fin (arity o) → X)

def choices (os : Enumeration O) (xs : Enumeration X) (arity : O → Nat) :
    Enumeration (Step O X arity) where
  values := os.values.flatMap fun o => (xs.tuples (arity o)).map (Sigma.mk o)
  complete
    | ⟨o,v⟩ => List.mem_flatMap.mpr ⟨o,os.complete _,List.mem_map.mpr ⟨v,xs.mem_tuples _ _,rfl⟩⟩

variable [Fintype O] (os : Enumeration O) (xs : Enumeration X)
variable (act : (o : O) → (Fin (arity o) → X) → X) (s : Finset X)

abbrev Evidence (x : X) :=
  {t : FinitaryTerm O arity ↥s // t.fold act Subtype.val = x}

abbrev Table (u : Finset X) := (x : ↥u) → Evidence act s x

def extend {u : Finset X} (f : Table act s u) : Table act s (next act u) := fun x =>
  if h : x.val ∈ u then f ⟨x,h⟩ else
    let all := choices os (xs.restrict u) arity
    let z := select (fun z : Step O ↥u arity => act z.1 (fun i => z.2 i) = x.val) all.values (by
      obtain ⟨o,_,e⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp x.property).resolve_left h)
      obtain ⟨v,_,e⟩ := Finset.mem_image.mp e
      exact ⟨⟨o,v⟩,all.complete _,e⟩)
    ⟨.node z.val.1 (fun i => (f (z.val.2 i)).val),
      (congrArg (act z.val.1) (funext fun i => (f (z.val.2 i)).property)).trans z.property.1⟩

/-- Store the current entries, carrying a proof that lookup returns exactly
the original derivation even if the enumeration repeats a value. -/
def materialize {u : Finset X} (f : Table act s u) : {g : Table act s u // g = f} := by
  let rows := (xs.restrict u).values.map fun z =>
    Sigma.mk (β := fun i : ↥u => Evidence act s i) z (f z)
  let get := fun x : ↥u => select (fun r => r.1 = x) rows
    ⟨⟨x,f x⟩,List.mem_map.mpr ⟨x,(xs.restrict u).complete x,rfl⟩,rfl⟩
  refine ⟨fun x => (get x).property.1 ▸ (get x).val.2,?_⟩
  funext x
  have lookup (r : {r // r.1 = x ∧ r ∈ rows}) :
      (r.property.1 ▸ r.val.2 : Evidence act s x) = f x := by
    obtain ⟨⟨y,t⟩,e,h⟩ := r
    obtain ⟨z,_,hz⟩ := List.mem_map.mp h
    cases hz
    cases e
    rfl
  exact lookup (get x)

/-- Without caching, each table entry is a suspended query. -/
def build (cache : Bool) (u : Finset X) (f : Table act s u) :
    (n : Nat) → Table act s (expand act u n)
  | 0 => f
  | n+1 => by
    rw [expand]
    by_cases h : next act u = u
    · rw [ite_eq_left h]; exact f
    · rw [ite_eq_right h]
      let g := extend os xs act s f
      exact build cache (next act u) (if cache then (materialize xs act s g).val else g) n

theorem build_eq (u : Finset X) (f : Table act s u) (n : Nat) :
    build os xs act s true u f n = build os xs act s false u f n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [build,build]
    simp only [(materialize xs act s (extend os xs act s f)).property, ite_self, ih]

variable [Fintype X]

def explain (cache : Bool) : Table act s (generate act s) :=
  build os xs act s cache s (fun x => ⟨.leaf x,rfl⟩) (Fintype.card X - s.card)

def query (cache : Bool) (x : X) : Option (Evidence act s x) :=
  if h : x ∈ generate act s then some (explain os xs act s cache ⟨x,h⟩) else none

theorem query_iff (cache : Bool) (x : X) :
    (query os xs act s cache x).isSome ↔ x ∈ generate act s := by
  unfold query
  split <;> simp_all

theorem query_eq (x : X) :
    query os xs act s true x = query os xs act s false x := by
  simp only [query,explain,build_eq]

end SquareKit.FiniteGeneration
