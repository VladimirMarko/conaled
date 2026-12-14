import Examples.SelectorSource

/-! Exactly how many tests distinguish every selector of a given arity? -/
namespace SelectionTrial.Many

abbrev Input (n : Nat) := Fin n → Fin 4
abbrev Pick (n : Nat) := Fin n × Observation
variable {n k : Nat}

def eval (p : Pick n) (x : Input n) : Nat :=
  match p.2 with
  | .parity => (x p.1).val % 2
  | .value => (x p.1).val

def Separates (tests : Fin k → Input n) : Prop :=
  Function.Injective (fun p : Pick n => fun i => eval p (tests i))

def bits (tests : Fin k → Input n) (a : Fin n) (i : Fin k) : Fin 2 :=
  ⟨(tests i a).val % 2,Nat.mod_lt _ (by decide)⟩

theorem low_bits (p : Pick n) (x : Input n) : eval p x % 2 = (x p.1).val % 2 := by
  unfold eval
  split <;> simp

/-- Parity patterns identify positions. A high input at that position reveals the mode. -/
theorem criterion (tests : Fin k → Input n) :
    Separates tests ↔ Function.Injective (bits tests) ∧ ∀ a, ∃ i, 2 ≤ (tests i a).val := by
  constructor
  · intro h
    constructor
    · intro a b same
      have eq : (a,Observation.parity) = (b,Observation.parity) :=
        h (funext fun i => congrArg Fin.val (congrFun same i))
      exact congrArg Prod.fst eq
    intro a
    by_contra bad
    push Not at bad
    have eq : (a,Observation.parity) = (a,Observation.value) :=
      h (funext fun i => Nat.mod_eq_of_lt (bad i))
    cases eq
  rintro ⟨inj,large⟩ p q eq
  have slot : p.1 = q.1 := by
    apply inj
    funext i
    apply Fin.ext
    change (tests i p.1).val % 2 = (tests i q.1).val % 2
    rw [← low_bits p,← low_bits q]
    exact congrArg (fun x => x % 2) (congrFun eq i)
  apply Prod.ext slot
  obtain ⟨i,big⟩ := large p.1
  have same := congrFun eq i
  simp only [eval,← slot] at same
  cases a : p.2 <;> cases b : q.2 <;> try rfl
  all_goals
    simp only [a,b] at same
    omega

theorem necessary (hn : 0 < n) (tests : Fin k → Input n) (h : Separates tests) :
    0 < k ∧ n ≤ 2^k := by
  constructor
  · by_contra e
    let a : Fin n := ⟨0,hn⟩
    have same : (a,Observation.parity) = (a,Observation.value) :=
      h (funext fun i => (e (Nat.zero_lt_of_lt i.isLt)).elim)
    cases same
  simpa [Fintype.card_fun] using
    Fintype.card_le_of_injective (bits tests) ((criterion tests).mp h).1

def high : Fin 2 → Fin 4 := fun b => ⟨b.val + 2,by omega⟩

def probes (code : Fin n ↪ (Fin k → Fin 2)) (i : Fin k) (a : Fin n) : Fin 4 :=
  high (code a i)

theorem sufficient (hk : 0 < k) (code : Fin n ↪ (Fin k → Fin 2)) :
    Separates (probes code) := by
  apply (criterion _).mpr
  constructor
  · intro a b eq
    apply code.injective
    funext i
    have e := congrArg Fin.val (congrFun eq i)
    simp only [bits,probes,high] at e
    apply Fin.ext
    omega
  intro a
  exact ⟨⟨0,hk⟩,Nat.le_add_left _ _⟩

theorem sharp (hn : 0 < n) :
    (∃ tests : Fin k → Input n, Separates tests) ↔ 0 < k ∧ n ≤ 2^k := by
  constructor
  · rintro ⟨tests,h⟩
    exact necessary hn tests h
  · rintro ⟨hk,hnk⟩
    obtain ⟨code⟩ : Nonempty (Fin n ↪ (Fin k → Fin 2)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hnk)
    exact ⟨_,sufficient hk code⟩

theorem identifies (tests : Fin k → Input n) (sep : Separates tests)
    {f : Input n → Nat} (member : ∃ q, f = eval q) {p : Pick n}
    (samples : ∀ i, f (tests i) = eval p (tests i)) : f = eval p := by
  obtain ⟨q,rfl⟩ := member
  exact congrArg eval (sep (funext samples))

end SelectionTrial.Many
