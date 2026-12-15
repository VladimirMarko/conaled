import SquareKit.FirstOrderRepresentation
import SquareKit.FirstOrderEvidence

/-! Recover the semantic class of a typed operation using only models of
the given equations. A representative exists in Prop. Selecting one
for every primitive is a further step. -/
namespace FirstOrderCompiler.Representation.Relative

section Products
open FirstOrderRelations
variable {A B : Type}

theorem mapVal_surjective (f : A → B) (h : Function.Surjective f) (a : Ty) :
    Function.Surjective (mapVal f a) := by
  induction a with
  | unit => exact fun _ => ⟨(), rfl⟩
  | base => exact h
  | prod a b ha hb =>
    intro y
    obtain ⟨x, hx⟩ := ha y.1
    obtain ⟨z, hz⟩ := hb y.2
    exact ⟨(x, z), Prod.ext hx hz⟩

variable (s : Setoid A)

abbrev pack (a : Ty) := mapVal (Quotient.mk s) a

theorem onto (a : Ty) : Function.Surjective (pack s a) :=
  mapVal_surjective _ Quotient.mk_surjective a

/-- Descend a function through every leaf of a product by currying.
The second lift respects equality by surjectivity of the first. -/
def descend (a : Ty) : ∀ {Y : Type} (f : Val A a → Y),
    (∀ x y, pack s a x = pack s a y → f x = f y) →
      { g : Val (Quotient s) a → Y // ∀ x, g (pack s a x) = f x } := by
  match a with
  | .unit => exact fun {_} f _ => ⟨f, fun _ => rfl⟩
  | .base => exact fun {_} f h => ⟨Quotient.lift f (fun x y e => h x y (Quotient.sound e)), fun _ => rfl⟩
  | .prod a b =>
    intro Y f h
    let right (x : Val A a) := descend b (fun z => f (x, z)) (fun u v e =>
      h (x, u) (x, v) (Prod.ext rfl e))
    let left := descend a (fun x => (right x).val) (by
      intro x y e
      funext z
      obtain ⟨w, rfl⟩ := onto s b z
      exact ((right x).property w).trans ((h (x, w) (y, w) (Prod.ext e rfl)).trans
        ((right y).property w).symm))
    exact ⟨fun p => left.val p.1 p.2, fun p =>
      (congrFun (left.property p.1) (pack s b p.2)).trans ((right p.1).property p.2)⟩

end Products

section Agreement
open FirstOrderRelations
variable {P : Ty → Ty → Type} {I A : Type} {Γ : Ctx} {a b : Ty}
variable (E : I → Equation P)

def Lawful (op : Algebra P A) : Prop := ∀ i, Equation.Holds op (E i)

/-- Semantic agreement over all small models of E at every environment. -/
def agreement (Γ : Ctx) : Setoid (Code P Γ) where
  r t u := ∀ (B : Type) (op : Algebra P B), Lawful E op → ∀ ρ, read op ρ t = read op ρ u
  iseqv := {
    refl := fun _ _ _ _ _ => rfl
    symm := fun h _ _ l ρ => (h _ _ l ρ).symm
    trans := fun h k _ _ l ρ => (h _ _ l ρ).trans (k _ _ l ρ) }

abbrev Free (Γ : Ctx) := Quotient (agreement E Γ)

def run (op : Algebra P A) (l : Lawful E op) (ρ : Val A (context Γ)) : Free E Γ → A :=
  Quotient.lift (read op ρ) (fun _ _ e => e A op l ρ)

theorem run_pack (op : Algebra P A) (l : Lawful E op) (ρ : Val A (context Γ))
    (a : Ty) (x : Val (Code P Γ) a) :
    mapVal (run E op l ρ) a (pack (agreement E Γ) a x) = mapVal (read op ρ) a x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

theorem ext (a : Ty) {x y : Val (Free E Γ) a}
    (h : ∀ (B : Type) (op : Algebra P B) (l : Lawful E op) (ρ : Val B (context Γ)),
      mapVal (run E op l ρ) a x = mapVal (run E op l ρ) a y) : x = y := by
  induction a with
  | unit => rfl
  | base =>
    obtain ⟨u, rfl⟩ := onto (agreement E Γ) .base x
    obtain ⟨v, rfl⟩ := onto (agreement E Γ) .base y
    exact Quotient.sound (s := agreement E Γ) (a := u) (b := v) h
  | prod a b ih jh =>
    apply Prod.ext
    · apply ih
      intro B op l ρ
      have eq := congrArg Prod.fst (h B op l ρ)
      exact eq
    · apply jh
      intro B op l ρ
      have eq := congrArg Prod.snd (h B op l ρ)
      exact eq

def operation (p : P a b) :=
  descend (agreement E Γ) a (fun x => pack (agreement E Γ) b (syntaxOp p x)) (by
    intro x y e
    apply ext
    intro B op l ρ
    have h := congrArg (mapVal (run E op l ρ) a) e
    rw [run_pack, run_pack] at h
    rw [run_pack, run_pack, evaluation op ρ p x, evaluation op ρ p y, h])

def freeOp : Algebra P (Free E Γ) := fun {_ _} p => (operation E p).val

theorem preserves_run (op : Algebra P A) (l : Lawful E op) (ρ : Val A (context Γ)) :
    Preserves (freeOp E) op (run E op l ρ) := by
  intro a b p x
  obtain ⟨z, rfl⟩ := onto (agreement E Γ) a x
  dsimp only [freeOp]
  rw [(operation (Γ := Γ) E p).property z, run_pack, run_pack, evaluation op ρ p z]

end Agreement

section Generators
open FirstOrderRelations Term
variable {P : Ty → Ty → Type} {A B I : Type} {Γ Δ : Ctx} {a : Ty}

theorem map_eval {op : Algebra P A} {op' : Algebra P B} {f : A → B} (h : Preserves op op' f)
    (t : Term P Γ a) (u : Val A (context Γ)) :
    mapVal f a (eval op t u) = eval op' t (mapVal f (context Γ) u) := by
  have compat : FirstOrderRelations.Compatible (graph f) op op' := by
    intro a b p x y e
    have eq := (related_iff _ _ _ _).mp e
    subst y
    exact (related_iff _ _ _ _).mpr (h p x)
  exact (related_iff _ _ _ _).mp (eval_related _ _ _ compat t ((related_iff _ _ _ _).mpr rfl))

def tuple : {Δ : Ctx} → Sub P Δ Γ → Term P Γ (context Δ)
  | [], _ => .unit
  | _ :: _, s => .pair (tuple (Sub.comp Sub.drop s)) (s .here)

theorem eval_tuple (op : Algebra P A) (s : Sub P Δ Γ) (ρ : Val A (context Γ)) :
    eval op (tuple s) ρ = Sub.pull op s ρ := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => exact Prod.ext (ih (Sub.comp Sub.drop s)) rfl

variable (E : I → Equation P)

def generators : Val (Free E Γ) (context Γ) :=
  pack (agreement E Γ) _ (expose (tuple Sub.ident))

theorem run_generators (op : Algebra P A) (l : Lawful E op) (ρ : Val A (context Γ)) :
    mapVal (run E op l ρ) _ (generators E) = ρ := by
  unfold generators
  rw [run_pack, map_expose, eval_tuple, Sub.pull_ident]

theorem generic_eval (t : Term P Γ a) :
    eval (freeOp E) t (generators E) = pack (agreement E Γ) a (expose t) := by
  apply ext
  intro B op l ρ
  rw [map_eval (preserves_run E op l ρ), run_generators, run_pack, map_expose]

theorem run_unique (op : Algebra P A) (l : Lawful E op) (ρ : Val A (context Γ))
    (f : Free E Γ → A) (h : Preserves (freeOp E) op f)
    (e : mapVal f _ (generators E) = ρ) : f = run E op l ρ := by
  funext x
  obtain ⟨t, rfl⟩ := onto (agreement E Γ) .base x
  have q := map_eval h t (generators E)
  rw [e, generic_eval] at q
  exact q


theorem free_lawful : Lawful E (freeOp (Γ := Γ) E) := by
  intro i σ
  apply ext
  intro B op l ρ
  rw [map_eval (preserves_run E op l ρ), map_eval (preserves_run E op l ρ), l i]

end Generators

section Requests
open FirstOrderRelations
variable {P : Ty → Ty → Type} {I : Type} {Γ : Ctx} {a b : Ty}
variable (E : I → Equation P)

def model (Γ : Ctx) : Equation.Model E := ⟨Free E Γ, freeOp E, free_lawful E⟩

abbrev Demand (a b : Ty) :=
  (M : Equation.Model E) → Val M.carrier a → Val M.carrier b

variable {E}

def Uniform (r : Demand E a b) : Prop :=
  ∀ (M N : Equation.Model E) (f : M.carrier → N.carrier),
    Preserves M.meaning N.meaning f → ∀ x,
      mapVal f b (r M x) = r N (mapVal f a x)

def denote (E : I → Equation P) (t : Term P [a] b) : Demand E a b :=
  fun M x => eval M.meaning t ((), x)

/-- Run the request on the quotient model at its formal input. -/
def recoverClass (r : Demand E a b) : Val (Free E [a]) b :=
  r (model E [a]) (pack (agreement E [a]) a (expose (.var .here)))

variable {X : Equation.Model E → Type}

/-- X records possible expansions. An empty fibre excludes the reduct. -/
abbrev Request (X : Equation.Model E → Type) (a b : Ty) :=
  (M : Equation.Model E) → X M → Val M.carrier a → Val M.carrier b

def Stable (r : Request X a b) : Prop :=
  ∀ (M N : Equation.Model E) (u : X M) (v : X N) (f : M.carrier → N.carrier),
    Preserves M.meaning N.meaning f → ∀ x,
      mapVal f b (r M u x) = r N v (mapVal f a x)

theorem Stable.specialize {r : Request X a b} (h : Stable r) (u : X (model E [a]))
    (M : Equation.Model E) (w : X M) (x : Val M.carrier a) :
    mapVal (run E M.meaning M.valid (Γ := [a]) ((), x)) b
      (r (model E [a]) u (pack (agreement E [a]) a (expose (.var .here)))) = r M w x := by
  refine (h (model E [a]) M u w _ (preserves_run E M.meaning M.valid (Γ := [a]) ((), x)) _).trans ?_
  apply congrArg (r M w)
  exact (run_pack E M.meaning M.valid (Γ := [a]) ((), x) a (expose (.var .here))).trans
    (map_expose M.meaning (Γ := [a]) ((), x) (.var .here))

theorem recoverClass_sound (r : Demand E a b) (h : Uniform r) (M : Equation.Model E)
    (x : Val M.carrier a) :
    mapVal (run E M.meaning M.valid (Γ := [a]) ((), x)) b (recoverClass r) = r M x := by
  let q : Request (E := E) (fun _ => Unit) a b := fun M _ => r M
  exact Stable.specialize (r := q) (fun M N _ _ => h M N) () M () x

/-- It suffices to expand the free model on the input. Representability
only asserts existence and does not choose an implementation. -/
theorem on_expansions (r : Request X a b) (free : Nonempty (X (model E [a]))) :
    Stable r ↔ ∃ t : Term P [a] b, ∀ M u, denote E t M = r M u := by
  constructor
  · intro h
    obtain ⟨u⟩ := free
    let generic := pack (agreement E [a]) a (expose (.var .here))
    obtain ⟨v, hv⟩ := onto (agreement E [a]) b (r (model E [a]) u generic)
    refine ⟨assemble b v, fun M w => ?_⟩
    funext x
    let f := run E M.meaning M.valid (Γ := [a]) ((), x)
    exact (eval_assemble M.meaning ((), x) b v).trans
      ((run_pack E M.meaning M.valid ((), x) b v).symm.trans
        ((congrArg (mapVal f b) hv).trans (h.specialize u M w x)))
  · rintro ⟨t, ht⟩ M N u v f hf x
    rw [← ht M u, ← ht N v]
    exact natural_realize t _ _ _ _ f hf x

/-- This specialization takes the trivial expansion of every reduct. -/
theorem representable (r : Demand E a b) :
    Uniform r ↔ ∃ t : Term P [a] b, denote E t = r := by
  let q : Request (E := E) (fun _ => Unit) a b := fun M _ => r M
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (on_expansions q ⟨()⟩).mp (fun M N _ _ => h M N)
    exact ⟨t, funext fun M => ht M ()⟩
  · rintro ⟨t, rfl⟩ M N f hf x
    exact natural_realize t _ _ _ _ f hf x

end Requests

section Classes
open FirstOrderRelations
variable {P : Ty → Ty → Type} {I : Type} {a b : Ty} {E : I → Equation P}

theorem uniform_denote (t : Term P [a] b) : Uniform (denote E t) :=
  (representable _).mpr ⟨t, rfl⟩

theorem class_eq (r : Demand E a b) (h : Uniform r) (t : Term P [a] b) :
    pack (agreement E [a]) b (expose t) = recoverClass r ↔ denote E t = r := by
  constructor
  · intro eq
    funext M x
    have he := recoverClass_sound r h M x
    rw [← eq] at he
    exact (map_expose M.meaning (Γ := [a]) ((), x) t).symm.trans
      ((run_pack E M.meaning M.valid (Γ := [a]) ((), x) b (expose t)).symm.trans he)
  · intro e
    apply ext
    intro A op l ρ
    rcases ρ with ⟨u, x⟩
    rw [run_pack, map_expose]
    exact (congrFun (congrFun e ⟨A, op, l⟩) x).trans
      (recoverClass_sound r h ⟨A, op, l⟩ x).symm

end Classes

section Interpretations
open Interpretation
variable {P Q R : Ty → Ty → Type} {I J : Type}
variable {E : I → Equation Q} {D : J → Equation R}

abbrev Family (P : Ty → Ty → Type) {Q : Ty → Ty → Type} {I : Type}
    (E : I → Equation Q) := ∀ {a b}, P a b → Demand E a b

def Implements (d : Family P E) (i : Interpretation P Q) : Prop :=
  ∀ {a b} (p : P a b), denote E (i p) = d p

def Representative (d : Family P E) :=
  ∀ {a b} (p : P a b), { t : Term Q [a] b // denote E t = d p }

def implement {d : Family P E} (c : Representative d) : Interpretation P Q := fun p => (c p).val

theorem implements {d : Family P E} (c : Representative d) : Implements d (implement c) :=
  fun p => (c p).property

/-- This direction from uniformity uses classical choice over the source
primitives. Use implement directly when representatives are supplied. -/
theorem family_iff (d : Family P E) :
    (∀ {a b} (p : P a b), Uniform (d p)) ↔ ∃ i, Implements d i := by
  constructor
  · intro h
    let c : Representative d := fun p =>
      Classical.choice (show Nonempty { t // denote E t = d p } from
        ((representable _).mp (h p)).elim (fun t ht => ⟨⟨t, ht⟩⟩))
    exact ⟨implement c, implements c⟩
  · rintro ⟨i, hi⟩ a b p
    exact (representable _).mpr ⟨i p, hi p⟩

def Restricts (E : I → Equation Q) (D : J → Equation R) (j : Interpretation Q R) : Prop :=
  ∀ (M : Equation.Model D) (k : I), Equation.Holds M.meaning (Equation.image j (E k))

def restrict {j : Interpretation Q R} (ok : Restricts E D j) (M : Equation.Model D) :
    Equation.Model E :=
  ⟨M.carrier, pull j M.meaning, fun k => (Equation.image_iff M.meaning j _).mp (ok M k)⟩

def along (d : Family P E) {j : Interpretation Q R} (ok : Restricts E D j) : Family P D :=
  fun p M => d p (restrict ok M)

theorem compose_implements {d : Family P E} {i : Interpretation P Q}
    (hi : Implements d i) {j : Interpretation Q R} (ok : Restricts E D j) :
    Implements (along d ok) (compose i j) := by
  intro a b p
  funext M x
  exact (eval_translate j M.meaning (i p) ((), x)).trans
    (congrFun (congrFun (hi p) (restrict ok M)) x)

end Interpretations

end FirstOrderCompiler.Representation.Relative
