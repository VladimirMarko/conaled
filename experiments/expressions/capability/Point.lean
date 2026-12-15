import Examples.ScopeLibrary

namespace MissingPoint
open SquareKit.Author FirstOrderCompiler

theorem no_image : ¬ Nonempty (Body binarySig noInputs) := by
  rintro ⟨c⟩
  exact Empty.elim <| eval (binaryMeaning Empty (fun x _ => x)) c ((), ())

theorem binary_rel {A B : Type} (f : A → A → A) (g : B → B → B) (R : A → B → Prop)
    (stable : ∀ a b c d, R a c → R b d → R (f a b) (g c d)) (t : BinaryCode)
    {x y : A} {u v : B} (hx : R x u) (hy : R y v) :
    R (binaryValue A f t x y) (binaryValue B g t u v) := by
  let r : Relational.RelRep := ⟨A,B,R⟩
  have law : FirstOrderRelations.Compatible r (binaryMeaning A f) (binaryMeaning B g) := by
    intro a b p i j hij
    cases p with
    | call name h =>
      have e : name = named 0 twoInputs := List.mem_singleton.mp h
      subst name
      change R i.1 j.1 ∧ R i.2 j.2 at hij
      exact stable i.1 i.2 j.1 j.2 hij.1 hij.2
  exact FirstOrderRelations.eval_related _ _ _ law t (x := ((),x,y)) (y := ((),u,v))
    ⟨trivial,hx,hy⟩

/-- One fixed program must work at every admitted pair, with arbitrary saved stack. -/
def Available (E : Word → Word → Prop) := ∃ c : BinaryCode, ∀ x y, E x y →
  ∀ (s : Tail) (z : StackOf s), binaryRun Word appendWord s c x y z = ([],z)

theorem criterion (E : Word → Word → Prop) :
    Available E ↔ (∀ x y, E x y → x = []) ∨ (∀ x y, E x y → y = []) := by
  constructor
  · rintro ⟨t,h⟩
    have eq (x y : Word) (e : E x y) : binaryValue Word appendWord t x y = [] := by
      have hh := h x y e [] ()
      rw [executes] at hh
      exact congrArg Prod.fst hh
    let pick := binaryValue Bool (fun i _ => i) t false true
    have forced (x y : Word) (e : E x y) : (if pick then y else x) = [] := by
      have h := binary_rel (fun i _ : Bool => i) appendWord
        (fun i w => w = [] → (if i then y else x) = [])
        (fun _ _ _ _ l _ z => l (List.append_eq_nil_iff.mp z).1) t
        (x := false) (y := true) (u := x) (v := y) (fun e => e) (fun e => e)
      exact h (eq x y e)
    cases hp : pick
    · exact .inl (fun x y e => by simpa only [hp, Bool.false_eq_true, ite_false] using forced x y e)
    · exact .inr (fun x y e => by simpa only [hp, ite_true] using forced x y e)
  · rintro (h|h)
    · refine ⟨firstArg binarySig, fun x y e s z => ?_⟩
      rw [executes, h x y e]
      rfl
    · refine ⟨secondArg binarySig, fun x y e s z => ?_⟩
      rw [executes, h x y e]
      rfl

theorem varying : ¬ Available (fun x y => x = [] ∨ y = []) := by
  intro h
  rcases (criterion _).mp h with h|h
  · cases h [true] [] (Or.inr rfl)
  · cases h [] [true] (Or.inl rfl)

def handler {A : Type} (f : A → A → A) (z s : A) (b : A → A) := f s (b z)

theorem handler_rel {A B : Type} (f : A → A → A) (g : B → B → B) (R : A → B → Prop)
    (mul : ∀ a b c d, R a c → R b d → R (f a b) (g c d))
    {z s : A} {w t : B} {b : A → A} {c : B → B}
    (point : R z w) (seed : R s t) (body : ∀ a d, R a d → R (b a) (c d)) :
    R (handler f z s b) (handler g w t c) :=
  mul _ _ _ _ seed (body _ _ point)

def contrast (x y : Word) : Word := if x = y then [] else [true]
theorem not_unit : contrast [] [false] ≠ [false] ∧ contrast [false] [] ≠ [false] := by decide

abbrev op := binaryCall binarySig 0 declared
abbrev fstCode := firstArg binarySig
abbrev sndCode := secondArg binarySig

theorem contrast_point (x y : Word) (s : Tail) (z : StackOf s) :
    binaryRun Word contrast s (op fstCode fstCode) x y z = ([],z) := by
  rw [executes]
  change (contrast x x,z) = ([],z)
  simp [contrast]

theorem contrast_client (x y : Word) (s : Tail) (z : StackOf s) :
    binaryRun Word contrast s (handler op (op fstCode fstCode) fstCode (op sndCode))
      x y z = (contrast x (contrast y []), z) := by
  rw [executes]
  apply congrArg (fun a => (a,z))
  exact handler_rel op contrast (fun t v => binaryValue Word contrast t x y = v)
    (fun _ _ _ _ e k => congrArg₂ contrast e k)
    (z := op fstCode fstCode) (s := fstCode) (w := []) (t := x)
    (b := op sndCode) (c := contrast y)
    (show contrast x x = [] by simp [contrast]) rfl (fun _ _ e => congrArg (contrast y) e)

def flipLeft (x _ : Bool) := !x

theorem flip_not_unit :
    flipLeft false false ≠ false ∧ flipLeft true false ≠ true := by decide

theorem flip_no_point : ¬ ∃ t : BinaryCode, ∀ x y, binaryValue Bool flipLeft t x y = false := by
  rintro ⟨t,h⟩
  have bad := binary_rel flipLeft flipLeft (· ≠ ·)
    (fun a _ b _ e _ => by cases a <;> cases b <;> simp_all [flipLeft]) t
    (x := false) (y := false) (u := true) (v := true) (by decide) (by decide)
  exact bad ((h _ _).trans (h _ _).symm)

theorem flip_client (x y : Bool) (b : Bool → Bool) (s : Tail) (z : StackMachine.Stack Bool s) :
    binaryRun Bool flipLeft s (op fstCode sndCode) x y z =
      (handler flipLeft false x b, z) := by
  rw [executes]
  rfl

theorem no_map : ¬ Nonempty (Maps (declare (named 1 noInputs) binarySig) binarySig) := by
  rintro ⟨m⟩
  exact no_image ⟨imageAt _ _ m (named 1 noInputs) (List.Mem.head _)⟩

def expose {A : Type} (z : A) (b : A → A) := b z

theorem reset_iff {A B : Type} (R : A → B → Prop) (z : A) (w : B) :
    (∀ (b : A → A) (c : B → B), (∀ a d, R a d → R (b a) (c d)) →
      R (expose z b) (expose w c)) ↔ R z w :=
  ⟨fun h => h id id (fun _ _ r => r), fun p _ _ h => h _ _ p⟩

theorem erase_iff {A : Type} (f : A → A → A) (z : A) :
    (∀ s, handler f z s id = s) ↔ (∀ s, f s z = s) := Iff.rfl

theorem erase_append (x y : Word) (s : Tail) (z : StackOf s) :
    binaryRun Word appendWord s fstCode x y z = (handler appendWord [] x id, z) := by
  rw [executes, (erase_iff appendWord []).mpr clean x]
  rfl

theorem no_raw_right_identity (z : BinaryCode) : ¬ ∀ s, op s z = s := by
  intro h
  cases h fstCode

end MissingPoint
