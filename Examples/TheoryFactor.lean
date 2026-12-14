import Examples.TheoryReplay

/-! Recover one operation on labels for a whole chain of finite models.
All models use the same carrier and observation map. -/
namespace SquareKit.FiniteTheory.Factor
open FirstOrderCompiler

variable {n : Nat} {σ : Vocabulary} {o : View n} {L M R : Model n}

/-- An operation on labels for each declared symbol. Entries outside the
image of the observation are unconstrained. -/
abbrev Table := (s : Symbol) → Val Nat s.arity.input → Nat

def inputs {A B : Type} (f : A → B) : (a : Arity) → Val A a.input → Val B a.input
  | .nullary, _ => ()
  | .unary, x => f x
  | .binary, (x,y) => (f x, f y)

theorem related_iff (o : View n) (a : Arity) (x y : Val (Value n) a.input) :
    FirstOrderRelations.Related (representation o) a.input x y ↔
      inputs o a x = inputs o a y := by
  cases a with
  | nullary => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | unary => rfl
  | binary => exact ⟨fun h => Prod.ext h.1 h.2,
      fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩

def representative (o : View n) (a : Nat) : Value n :=
  ((List.finRange (n+1)).find? (fun x => o x == a)).getD 0

theorem observed (o : View n) (x : Value n) : o (representative o (o x)) = o x := by
  unfold representative
  cases h : (List.finRange (n+1)).find? (fun y => o y == o x) with
  | none => exact False.elim (List.find?_eq_none.mp h x (List.mem_finRange x) (by simp))
  | some y =>
    have hy := List.find?_some h
    exact eq_of_beq hy

theorem section_on_image (o : View n) (a : Arity) (x : Val (Value n) a.input) :
    inputs o a (inputs (representative o) a (inputs o a x)) = inputs o a x := by
  cases a with
  | nullary => rfl
  | unary => exact observed o x
  | binary => exact Prod.ext (observed o x.1) (observed o x.2)

def derive (o : View n) (L : Model n) : Table :=
  fun s key => o (applyTable L s (inputs (representative o) s.arity key))

def Fits (o : View n) (f : Table) (M : Model n) (s : Symbol) : Prop :=
  ∀ x, o (applyTable M s x) = f s (inputs o s.arity x)

variable {f : Table} {s : Symbol}

theorem law (a : Fits o f L s) (b : Fits o f R s) : Law o L R s := by
  intro x y e
  exact (a x).trans ((congrArg (f s) ((related_iff o _ x y).mp e)).trans (b y).symm)

theorem transfer (h : Law o L R s) (a : Fits o f L s) : Fits o f R s :=
  fun x => (h x x ((related_iff o _ x x).mpr rfl)).symm.trans (a x)

theorem recover (h : Law o L R s) : Fits o (derive o L) L s := by
  intro x
  have e := h (inputs (representative o) s.arity (inputs o s.arity x)) x
    ((related_iff o _ _ x).mpr (section_on_image o _ x))
  exact (h x x ((related_iff o _ x x).mpr rfl)).trans e.symm

def Matches (σ : Vocabulary) (o : View n) (f : Table) (M : Model n) : Prop :=
  ∀ s ∈ σ, Fits o f M s

def All (σ : Vocabulary) (o : View n) (f : Table) (R L : Model n) (ms : List (Model n)) : Prop :=
  ∀ M ∈ L :: (ms ++ [R]), Matches σ o f M

theorem chain {ms : List (Model n)} (h : All σ o f R L ms) : Chain σ o R L ms := by
  induction ms generalizing L with
  | nil =>
    simp only [All, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true] at h
    exact fun s hs => law (h.1 s hs) (h.2 s hs)
  | cons M ms ih =>
    rw [Chain]
    have step : All σ o f R M ms := fun X hx => h X (List.mem_cons_of_mem _ hx)
    exact ⟨fun s hs => law (h L (by simp) s hs) (step M (by simp) s hs), ih step⟩

theorem propagate {ms : List (Model n)} (h : Chain σ o R L ms)
    (a : Matches σ o f L) : All σ o f R L ms := by
  induction ms generalizing L with
  | nil =>
    simp only [All, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    rw [Chain] at h
    exact ⟨a, fun s hs => transfer (h s hs) (a s hs)⟩
  | cons M ms ih =>
    rw [Chain] at h
    rw [All, List.forall_mem_cons]
    exact ⟨a, ih h.2 (fun s hs => transfer (h.1 s hs) (a s hs))⟩

theorem chain_iff (σ : Vocabulary) (o : View n) (R L : Model n) (ms : List (Model n)) :
    Chain σ o R L ms ↔ All σ o (derive o L) R L ms := by
  refine ⟨fun h => propagate h ?_, chain⟩
  intro s hs
  cases ms with
  | nil =>
    rw [Chain] at h
    exact recover (h s hs)
  | cons M ms =>
    rw [Chain] at h
    exact recover (h.1 s hs)

end SquareKit.FiniteTheory.Factor
