import SquareKit.Internal.GraphArtifactEquality

namespace AuthorSource
open Lean SquareKit.Internal GraphArtifactEquality

abbrev E := CoreSyntax.Expr

inductive Term where
  | ref (word : String)
  | app (fn arg : Term)
  | lam (word : String) (domain body : Term)
  | all (word : String) (domain body : Term)
  deriving DecidableEq

abbrev Globals := List (String × Name)

def levels (n : Name) : List Level := if n = `SquareKit.Author.splitBit then [.zero] else []

def fresh (g : Globals) (xs : List String) (x : String) :=
  x ∉ xs ∧ g.lookup x = none ∧ x ∉ ["all", "fn", "compute"]

instance (g xs x) : Decidable (fresh g xs x) := by unfold fresh; infer_instance

/-- Ordered arguments and de Bruijn indices are part of the observation.
A binder only enters scope in its body. -/
inductive Resolves (g : Globals) : List String → Term → E → Prop where
  | bound (h : xs[i]? = some x) : Resolves g xs (.ref x) (.bvar i)
  | free (h : x ∉ xs) (e : g.lookup x = some n) :
      Resolves g xs (.ref x) (.const n (levels n))
  | app (f : Resolves g xs t p) (a : Resolves g xs u q) :
      Resolves g xs (.app t u) (.app p q)
  | lam (ok : fresh g xs x) (a : Resolves g xs t p) (b : Resolves g (x :: xs) u q) :
      Resolves g xs (.lam x t u) (.lam p q)
  | all (ok : fresh g xs x) (a : Resolves g xs t p) (b : Resolves g (x :: xs) u q) :
      Resolves g xs (.all x t u) (.all p q)

def resolve (g : Globals) (xs : List String) : Term → Option E
  | .ref x =>
    match xs.idxOf? x with
    | some i => some (.bvar i)
    | none => (g.lookup x).map fun n => .const n (levels n)
  | .app t u => (resolve g xs t).bind fun p => (resolve g xs u).bind fun q => some (.app p q)
  | .lam x a b => if fresh g xs x then
      (resolve g xs a).bind fun p => (resolve g (x :: xs) b).bind fun q => some (.lam p q)
    else none
  | .all x a b => if fresh g xs x then
      (resolve g xs a).bind fun p => (resolve g (x :: xs) b).bind fun q => some (.all p q)
    else none


theorem resolve_sound {g : Globals} {xs : List String} {t : Term} {p : E}
    (h : resolve g xs t = some p) : Resolves g xs t p := by
  induction t generalizing xs p with
  | ref x =>
    simp only [resolve] at h
    split at h
    · cases h
      rename_i i hi
      obtain ⟨h, e, _⟩ := List.idxOf?_eq_some_iff.mp hi
      exact .bound (List.getElem?_eq_some_iff.mpr ⟨h,e⟩)
    · rename_i hi
      simp at h
      obtain ⟨n, hn, rfl⟩ := h
      exact .free (List.idxOf?_eq_none_iff.mp hi) hn
  | app t u ih jh =>
    simp only [resolve, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨a, ha, b, hb, rfl⟩
    exact .app (ih ha) (jh hb)
  | lam x a b ih jh | all x a b ih jh =>
    by_cases ok : fresh g xs x
    · simp only [resolve, ok, ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨p, hp, q, hq, rfl⟩
      constructor <;> first | exact ok | exact ih hp | exact jh hq
    · simp [resolve, ok] at h

/-- The second parameter type and result still see the first parameter. -/
example : Resolves [("W", `D)] []
    (.all "x" (.ref "W") (.all "y" (.ref "x") (.ref "x")))
    (.all (.const `D []) (.all (.bvar 0) (.bvar 1))) := by
  apply resolve_sound
  rfl

inductive Entry where
  | use (name : String)
  | declare (name : String) (proof : Bool) (type : Term) (body : Option Term)
  deriving DecidableEq

def Entry.key : Entry → String × Name
  | .use x => (x, .str `SquareKit.Author x)
  | .declare x .. => (x, .str `AuthorText ("user_" ++ x))

abbrev Snapshot := Name → Option ConstantInfo

/-- Require the imported definition itself, or the imported theorem's interface. -/
def pinned : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => valEq a.toConstantVal b.toConstantVal
  | a@(.defnInfo _), b@(.defnInfo _) => constantEq a b
  | _, _ => false

def Agrees : ConstantInfo → ConstantInfo → Prop
  | .thmInfo a, .thmInfo b => a.toConstantVal = b.toConstantVal
  | .defnInfo a, .defnInfo b => a = b
  | _, _ => False

theorem pinned_sound {a b} (h : pinned a b = true) : Agrees a b := by
  cases a <;> cases b <;> try contradiction
  · exact ConstantInfo.defnInfo.inj (constantEq_sound h)
  · exact valEq_sound h

def supports (proof : Bool) (name : Name) : ConstantInfo → Bool
  | .defnInfo v =>
      decide (proof = false ∧ v.name = name ∧ v.levelParams = [] ∧
        v.all = [name] ∧ v.safety = .safe)
  | .thmInfo v =>
      decide (proof = true ∧ v.name = name ∧ v.levelParams = [] ∧ v.all = [name])
  | _ => false

def matchesTerm (g : Globals) (t : Term) (actual : Lean.Expr) : Bool :=
  match resolve g [] t with
  | none => false
  | some e => decide (CoreSyntax.Expr.ofLean actual = some e)

def Reflects (g : Globals) (t : Term) (actual : Lean.Expr) : Prop :=
  ∃ e, CoreSyntax.Expr.ofLean actual = some e ∧ Resolves g [] t e

theorem matchesTerm_sound {g t a} (h : matchesTerm g t a = true) : Reflects g t a := by
  unfold matchesTerm at h
  split at h
  · contradiction
  · exact ⟨_, of_decide_eq_true h, resolve_sound (by assumption)⟩

theorem Resolves.complete {g xs t p} (r : Resolves g xs t p) (distinct : xs.Nodup) :
    resolve g xs t = some p := by
  induction r with
  | @bound xs i x h =>
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
    have first : xs.idxOf? x = some i := by
      refine List.idxOf?_eq_some_iff.mpr ⟨hi, hx, ?_⟩
      intro j hj he
      exact (Nat.ne_of_lt hj) (distinct.getElem_inj.mp (he.trans hx.symm))
    simp [resolve, first]
  | free h e => simp [resolve, List.idxOf?_eq_none_iff.mpr h, e]
  | app _ _ ih jh => simp [resolve, ih distinct, jh distinct]
  | lam ok _ _ ih jh | all ok _ _ ih jh =>
    simp [resolve, ok, ih distinct, jh (List.nodup_cons.mpr ⟨ok.1, distinct⟩)]

/-- In particular two accepted bodies for the same named proof have
identical constant occurrences, argument positions and binder indices. -/
theorem Reflects.unique {g t a b} (p : Reflects g t a) (q : Reflects g t b) :
    CoreSyntax.Expr.ofLean a = CoreSyntax.Expr.ofLean b := by
  obtain ⟨e, ea, ha⟩ := p
  obtain ⟨f, fb, hb⟩ := q
  rw [ea, fb, ← ha.complete .nil, ← hb.complete .nil]

def testEntry (base live : Snapshot) (g : Globals) (e : Entry) : Bool :=
  match live e.key.2 with
  | none => false
  | some a =>
    match e with
    | .use x => match base (Entry.use x).key.2 with
      | none => false
      | some b => pinned b a
    | .declare x proof ty body =>
      supports proof (.str `AuthorText ("user_" ++ x)) a && matchesTerm g ty a.type &&
        match body, a.value? true with
        | none, some _ => proof
        | some t, some v => matchesTerm g t v
        | _, _ => false

def Accounts (base live : Snapshot) (g : Globals) (e : Entry) : Prop :=
  ∃ a, live e.key.2 = some a ∧
    match e with
    | .use x => ∃ b, base (Entry.use x).key.2 = some b ∧ Agrees b a
    | .declare x proof ty body =>
        supports proof (.str `AuthorText ("user_" ++ x)) a = true ∧ Reflects g ty a.type ∧
        ∃ v, a.value? true = some v ∧
          match body with
          | none => proof = true
          | some t => Reflects g t v

theorem testEntry_sound {base live g e} (h : testEntry base live g e = true) :
    Accounts base live g e := by
  unfold testEntry at h
  split at h
  · contradiction
  next a ha =>
    refine ⟨a, ha, ?_⟩
    cases e with
    | use x =>
      simp only at h
      split at h
      · contradiction
      · exact ⟨_, by assumption, pinned_sound h⟩
    | declare x proof ty body =>
      simp only [Bool.and_eq_true] at h
      refine ⟨h.1.1, matchesTerm_sound h.1.2, ?_⟩
      have hb := h.2
      cases body <;> cases hv : a.value? true <;> simp [hv] at hb ⊢
      · exact hb
      · exact matchesTerm_sound hb

/-- Failure reports the first offending source name. -/
def firstError (base live : Snapshot) (g : Globals) : List Entry → Option String
  | [] => none
  | e :: es =>
    if fresh g [] e.key.1 ∧ testEntry base live g e = true then
      firstError base live (e.key :: g) es
    else some e.key.1

inductive Corresponds (base live : Snapshot) : Globals → List Entry → Prop where
  | nil : Corresponds base live g []
  | cons (ok : fresh g [] e.key.1) (account : Accounts base live g e)
      (rest : Corresponds base live (e.key :: g) es) : Corresponds base live g (e :: es)

theorem firstError_sound {base live g es} (h : firstError base live g es = none) :
    Corresponds base live g es := by
  induction es generalizing g with
  | nil => exact .nil
  | cons e es ih =>
    rw [firstError] at h
    split at h
    next ok => exact .cons ok.1 (testEntry_sound ok.2) (ih h)
    · contradiction

end AuthorSource
