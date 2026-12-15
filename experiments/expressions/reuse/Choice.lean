import Reader

namespace AuthorSource

/-- A proposed argument may replace the reserved word only as an argument.
Lambda domains and names, references and application order stay fixed. -/
inductive Expands : Term → Term → Prop where
  | fixed : Expands t t
  | lam : Expands b c → Expands (.lam x a b) (.lam x a c)
  | app : Expands f g → Expands a b → Expands (.app f a) (.app g b)
  | fill : Expands f g → Expands (.app f (.ref "guess")) (.app g b)

def expands : Term → Term → Bool
  | .lam x a b, .lam y d c => decide (x = y ∧ a = d) && expands b c
  | .app f a, .app g b => expands f g && (decide (a = .ref "guess") || expands a b)
  | a, b => decide (a = b)

theorem expands_sound {a b} (h : expands a b = true) : Expands a b := by
  induction a generalizing b with
  | app f a hf ha =>
    cases b <;> simp [expands] at h
    rcases h with ⟨h, rfl | h'⟩
    · exact .fill (hf h)
    · exact .app (hf h) (ha h')
  | lam x a c _ ih =>
    cases b <;> simp [expands] at h
    rcases h with ⟨⟨rfl, rfl⟩, h⟩
    exact .lam (ih h)
  | ref | all =>
    change decide (_ = b) = true at h
    cases of_decide_eq_true h
    exact .fixed

inductive Permitted : Entry → Entry → Prop where
  | fixed : Permitted e e
  | proof : Expands a b → Permitted (.declare x true t (some a)) (.declare x true t (some b))

def permitted (s e : Entry) : Bool :=
  match s, e with
  | .declare x true t (some a), .declare y true u (some b) =>
    decide (x = y ∧ t = u) && expands a b
  | _, _ => decide (s = e)

theorem permitted_sound {s e} (h : permitted s e = true) : Permitted s e := by
  unfold permitted at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, h⟩
    exact .proof (expands_sound h)
  · cases of_decide_eq_true h
    exact .fixed

inductive Expansion : List Entry → List Entry → Prop where
  | nil : Expansion [] []
  | cons : Permitted s e → Expansion ss es → Expansion (s :: ss) (e :: es)

def changed : List Entry → List Entry → Option String
  | [], [] => none
  | s :: ss, e :: es => if permitted s e then changed ss es else some s.key.1
  | _, _ => some "entry count"

theorem changed_sound {ss es} (h : changed ss es = none) : Expansion ss es := by
  induction ss generalizing es with
  | nil => cases es <;> first | exact .nil | contradiction
  | cons s ss ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [changed] at h
      split at h
      next ok => exact .cons (permitted_sound ok) (ih h)
      · contradiction

/-- Check the permitted edits and then compare all resolved occurrences with installed code. -/
def inspect (base live : Snapshot) (ss es : List Entry) : Option String :=
  (changed ss es).or (firstError base live [] es)

theorem inspect_sound {base live ss es} (h : inspect base live ss es = none) :
    Expansion ss es ∧ Corresponds base live [] es := by
  unfold inspect at h
  cases h' : changed ss es with
  | some _ => rw [h'] at h; contradiction
  | none =>
    rw [h'] at h
    exact ⟨changed_sound h', firstError_sound h⟩

end AuthorSource
