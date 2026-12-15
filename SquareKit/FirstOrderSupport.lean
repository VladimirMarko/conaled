import SquareKit.FirstOrderRepresentation

/-! Eliminate unavailable operations by evaluating first-order terms on
optional syntax. A second run on two values detects exactly when the
result is independent of every unavailable interpretation. -/
namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P Q : Ty → Ty → Type} {a b c : Ty} {A B : Type}

abbrev Policy (P : Ty → Ty → Type) := (a b : Ty) → P a b → Bool

variable (keep : Policy P)

def Allowed (a b : Ty) := {p : P a b // keep _ _ p = true}

def collect : (a : Ty) → Val (Option A) a → Option (Val A a)
  | .unit, _ => some ()
  | .base, x => x
  | .prod a b, x => do return (← collect a x.1, ← collect b x.2)

def absent : (a : Ty) → Val (Option A) a
  | .unit => ()
  | .base => none
  | .prod a b => (absent a, absent b)

theorem collect_some (a : Ty) (x : Val A a) :
    collect a (mapVal some a x) = some x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => simp [mapVal, collect, ih, jh]

theorem some_collect (a : Ty) (x : Val (Option A) a) (y : Val A a) :
    collect a x = some y → mapVal some a y = x := by
  induction a with
  | unit => intro; rfl
  | base => exact Eq.symm
  | prod a b ih jh =>
    cases h : collect a x.1 <;> cases k : collect b x.2 <;> simp [collect, h, k]
    rintro rfl
    exact Prod.ext (ih _ _ h) (jh _ _ k)

/-- Unavailable outputs are absent at every base leaf. A primitive with some
missing input is conservatively allowed to depend on that input everywhere. -/
def partialOp (op : Algebra (Allowed keep) A) : Algebra P (Option A) :=
  fun {_ b} p x =>
    if h : keep _ _ p then
      match collect _ x with
      | some u => mapVal some b (op ⟨p,h⟩ u)
      | none => absent b
    else absent b

/-- Reify a term that uses only available primitives. Can unfold shared lets. -/
def reduce (t : Term P [a] b) : Option (Term (Allowed keep) [a] b) :=
  let x := mapVal (some (α := Code (Allowed keep) [a])) a (expose (.var .here))
  (collect b (eval (partialOp keep syntaxOp) t ((),x))).map (assemble b)


def restrict (op : Algebra P B) : Algebra (Allowed keep) B :=
  fun {_ _} p => op p.val

def approx (f : A → B) : Relational.RelRep :=
  ⟨Option A, B, fun x y => ∀ u, x = some u → f u = y⟩

theorem absent_related (f : A → B) (a : Ty) (y : Val B a) :
    Related (approx f) a (absent a) y := by
  induction a with
  | unit => trivial
  | base => intro u h; cases h
  | prod a b ih jh => exact ⟨ih y.1,jh y.2⟩

theorem full_iff (f : A → B) (a : Ty) (x : Val A a) (y : Val B a) :
    Related (approx f) a (mapVal some a x) y ↔ mapVal f a x = y := by
  induction a with
  | unit => exact iff_of_true trivial rfl
  | base =>
    change (∀ u, some x = some u → f u = y) ↔ f x = y
    exact ⟨fun h => h x rfl, fun h u e => (congrArg f (Option.some.inj e)).symm.trans h⟩
  | prod a b ih jh =>
    change Related _ a _ _ ∧ Related _ b _ _ ↔ _
    rw [ih, jh]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem compatible (op : Algebra (Allowed keep) A) (g : Algebra P B)
    (f : A → B) (h : Preserves op (restrict keep g) f) :
    Compatible (approx f) (partialOp keep op) g := by
  intro a b p x y r
  dsimp only [partialOp]
  split
  · rename_i k
    cases e : collect a x with
    | none => exact absent_related f _ _
    | some u =>
      erw [← some_collect a x u e] at r
      have eq := (full_iff f a u y).mp r
      subst y
      exact (full_iff f _ _ _).mpr (h ⟨p,k⟩ u)
  · exact absent_related f _ _

theorem sound (t : Term P [a] b) (u : Term (Allowed keep) [a] b) (e : reduce keep t = some u)
    (g : Algebra P B) (x : Val B a) :
    eval (restrict keep g) u ((),x) = eval g t ((),x) := by
  unfold reduce at e
  obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp e
  let f := read (restrict keep g) (Γ := [a]) ((),x)
  have r := eval_related _ _ _ (compatible keep syntaxOp g f (evaluation _ _)) t
    (x := ((), mapVal some a (expose (.var .here)))) (y := ((),x))
    ⟨trivial, (full_iff f a _ x).mpr (map_expose _ _ (.var .here))⟩
  erw [← some_collect _ _ _ h] at r
  exact (eval_assemble _ _ _ _).trans ((full_iff f b _ _).mp r)


def point : (a : Ty) → Val Unit a
  | .unit | .base => ()
  | .prod a b => (point a, point b)

theorem to_point (a : Ty) (x : Val Unit a) : x = point a := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

def trivialOp : Algebra P Unit := fun {_ b} _ _ => point b

def squash (_ : A) := ()

theorem map_squash (a : Ty) (x : Val A a) :
    mapVal (Option.map squash) a (mapVal some a x) = mapVal some a (point a) := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

theorem map_absent (a : Ty) :
    mapVal (Option.map (squash (A := A))) a (absent a) = absent a := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext ih jh

theorem map_collect (a : Ty) (x : Val (Option A) a) :
    collect a (mapVal (Option.map squash) a x) = (collect a x).map (fun _ => point a) := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh =>
    simp only [mapVal, collect, ih, jh]
    cases collect a x.1 <;> cases collect b x.2 <;> rfl

theorem erases (op : Algebra (Allowed keep) A) :
    Preserves (partialOp keep op) (partialOp keep trivialOp) (Option.map squash) := by
  intro a b p x
  dsimp only [partialOp]
  split
  · rw [map_collect]
    cases collect a x with
    | none => exact map_absent _
    | some u => exact map_squash b _
  · exact map_absent _

/-- Vary only the missing operations, at every small algebra. -/
def Independent (t : Term P [a] b) : Prop :=
  ∀ (X : Type) (g h : Algebra P X), (∀ {i j} (p : P i j), keep i j p → ∀ x, g p x = h p x) →
    ∀ x, eval g t ((),x) = eval h t ((),x)

def total : Algebra P (Option Unit) :=
  fun {a b} p x =>
    if keep a b p then partialOp keep trivialOp p x else mapVal some b (point b)

theorem marked : Preserves (trivialOp (P := P)) (total keep) some := by
  intro a b p x
  dsimp only [total,partialOp]
  split
  · rw [collect_some]; rfl
  · rfl

theorem detects (t : Term P [a] b) :
    (reduce keep t).isSome = true ↔
      eval (partialOp keep trivialOp) t ((),mapVal some a (point a)) =
        eval (total keep) t ((),mapVal some a (point a)) := by
  let v : Val (Code (Allowed keep) [a]) a := expose (.var .here)
  have mark := natural_realize t _ _ _ _ _ (marked keep) (point a)
  have h := natural_realize t _ _ _ _ _ (erases keep syntaxOp) (mapVal some a v)
  rw [map_squash] at h
  unfold realize at h mark
  rw [← h, ← mark, to_point _ (eval trivialOp t ((),point a))]
  let y := eval (partialOp keep syntaxOp) t ((),mapVal some a v)
  change ((collect b y).map (assemble b)).isSome = true ↔ _
  rw [Option.isSome_map]
  constructor
  · intro ok
    obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp ok
    exact (congrArg (mapVal (Option.map squash) b) (some_collect b y z e).symm).trans (map_squash b z)
  · intro eq
    have e := congrArg (collect b) eq
    rw [map_collect, collect_some] at e
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp e
    exact Option.isSome_iff_exists.mpr ⟨v,hv⟩


def Implements (t : Term P [a] b) (u : Term (Allowed keep) [a] b) : Prop :=
  ∀ (X : Type) (g : Algebra P X) x, eval (restrict keep g) u ((),x) = eval g t ((),x)

theorem Implements.independent {t : Term P [a] b} {u : Term (Allowed keep) [a] b}
    (ok : Implements keep t u) : Independent keep t := by
  intro X g h agree x
  have eq : @Eq (Algebra (Allowed keep) X) (restrict keep g) (restrict keep h) := by
    funext i j p y
    exact agree p.val p.property y
  rw [← ok _ g, ← ok _ h, eq]

theorem complete (t : Term P [a] b) : (reduce keep t).isSome = true ↔ Independent keep t := by
  constructor
  · intro ok X g h agree x
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp ok
    exact Implements.independent keep (u := u) (fun _ o => sound keep t u e o) X g h agree x
  · intro h
    apply (detects keep t).mpr
    apply h
    intro i j p hp x
    simp only [total, hp, ite_true]

theorem exists_iff (t : Term P [a] b) :
    (∃ u, Implements keep t u) ↔ Independent keep t := by
  constructor
  · rintro ⟨u,ok⟩
    exact Implements.independent keep ok
  · intro independent
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp ((complete keep t).mpr independent)
    exact ⟨u,fun _ g => sound keep t u e g⟩

open Interpretation

theorem plug_ok {t : Term P [a] b} {u : Term (Allowed keep) [a] b}
    {s : Term P [c] a} {v : Term (Allowed keep) [c] a}
    (h : Implements keep t u) (k : Implements keep s v) :
    Implements keep (plug t s) (plug u v) := by
  intro X g x
  simp only [plug, Term.Sub.eval_substitution, Term.Sub.pull_pair]
  rw [k]
  exact h _ _ _

theorem translate_ok (i : Interpretation Q P) (j : Interpretation Q (Allowed keep))
    (ok : ∀ {x y} (p : Q x y), Implements keep (i p) (j p)) (t : Term Q [a] b) :
    Implements keep (translate i t) (translate j t) := by
  intro X g x
  rw [eval_translate,eval_translate]
  have eq : @Eq (Algebra Q X) (pull j (restrict keep g)) (pull i g) := by
    funext a b p v
    exact ok p X g v
  rw [eq]

/-- Check availability without building or comparing symbolic outputs. -/
def check (t : Term P [a] b) : Bool :=
  (collect b (eval (partialOp keep trivialOp) t ((),mapVal some a (point a)))).isSome

theorem check_iff (t : Term P [a] b) : check keep t = true ↔ Independent keep t := by
  rw [← complete, detects]
  have mark := natural_realize t _ _ _ _ _ (marked keep) (point a)
  unfold realize at mark
  rw [← mark, to_point _ (eval trivialOp t ((),point a))]
  unfold check
  constructor
  · intro ok
    obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp ok
    exact ((congrArg (mapVal some b) (to_point b v)).symm.trans
      (some_collect b _ v e)).symm
  · intro eq
    rw [eq, collect_some]
    rfl

/-- A witness of literal syntax preservation can avoid reification entirely. -/
def includeOp : Interpretation (Allowed keep) P := fun p => .prim p.val (.var .here)

theorem exact_implementation (t : Term P [a] b) (u : Term (Allowed keep) [a] b)
    (h : Interpretation.translate (includeOp keep) u = t) : Implements keep t u := by
  subst t
  intro X g x
  rw [Interpretation.eval_translate]
  rfl

variable {Γ : Ctx}
/-- Change only the labels on primitive instructions, retaining every let. -/
def literal : {Γ : Ctx} → {a : Ty} → Term P Γ a → Option (Term (Allowed keep) Γ a)
  | _, _, .unit => some .unit
  | _, _, .var v => some (.var v)
  | _, _, .pair p q => do return .pair (← literal p) (← literal q)
  | _, _, .fst p => (literal p).map .fst
  | _, _, .snd p => (literal p).map .snd
  | _, _, .letE p q => do return .letE (← literal p) (← literal q)
  | _, _, .prim p t =>
    if h : keep _ _ p then (literal t).map (.prim ⟨p,h⟩) else none

theorem literal_include (u : Term (Allowed keep) Γ a) :
    literal keep (translate (includeOp keep) u) = some u := by
  induction u with
  | prim p t ih =>
    change literal keep (.prim p.val (translate _ t)) = _
    rw [literal, dite_eq_left p.property, ih]
    rfl
  | _ => simp_all [translate,literal]

theorem include_literal (t : Term P Γ a) (u : Term (Allowed keep) Γ a)
    (e : literal keep t = some u) : translate (includeOp keep) u = t := by
  induction t with
  | unit | var => simp [literal] at e; subst u; rfl
  | fst t ih | snd t ih =>
    simp only [literal, Option.map_eq_some_iff] at e
    obtain ⟨v,h,rfl⟩ := e
    rw [translate,ih v h]
  | pair x y ih jh | letE x y ih jh =>
    cases hx : literal keep x <;> cases hy : literal keep y <;> simp [literal,hx,hy] at e
    subst u
    rw [translate,ih _ hx,jh _ hy]
  | prim p t ih =>
    rw [literal] at e
    split at e
    · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp e
      exact congrArg (Term.prim p) (ih v h)
    · contradiction

theorem literal_iff (t : Term P Γ a) (u : Term (Allowed keep) Γ a) :
    literal keep t = some u ↔ translate (includeOp keep) u = t := by
  refine ⟨include_literal keep t u, ?_⟩
  rintro rfl
  exact literal_include keep u

end FirstOrderCompiler.Support
