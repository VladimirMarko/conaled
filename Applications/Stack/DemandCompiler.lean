import Applications.Stack.DemandPlan

/-! Demand-driven compiler for total terms. Retained calls consume full inputs.
Charge the cost of rebuilding demanded unit leaves only on failed calls.
The same translation under a total policy performs cleanup with no surcharge. -/

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}
theorem at_least_one {P : Ty → Ty → Type} (t : Term P Γ a) (s : List Ty) :
    1 ≤ (compileCode t s).instructions := by
  unfold compileCode
  cases t with
  | var v =>
    cases v with
    | here => exact le_rfl
    | there v => exact Nat.le_add_right 1 _
  | unit => exact le_rfl
  | pair t u =>
    erw [(uniform_compile unitMeaning t).pair_instructions (uniform_compile unitMeaning u) s]
    omega
  | letE t u => rw [instructions_letE]; omega
  | fst t | snd t | prim _ t =>
    erw [Program.instructions_append]
    exact Nat.le_add_left _ _


theorem change_steps (t : Term P Γ a) (h : a = b) (s : List Ty) :
    (compileCode (changeResult h t) s).instructions = (compileCode t s).instructions := by
  cases h; rfl

theorem Built.same (p : Built r t (Slice.full a) x i) : p.shape.ty = a :=
  (congrArg Slice.ty (Slice.exact_full _ p.covers)).trans (Slice.ty_full a)

def Built.get (p : Built r t (Slice.full a) x i) : Term Q x.target a :=
  changeResult p.same p.term

theorem Built.get_eval (p : Built r t (Slice.full a) x i)
    (g : Algebra P A) (ρ : Val A (context Γ)) :
    eval (r.op g) p.get (x.project ρ) = eval g t ρ := by
  apply eq_of_heq
  refine (change_eval p.same p.term _ _).trans ((heq_of_eq (p.result g ρ)).trans ?_)
  generalize eval g t ρ = y
  exact (congrArg (fun s : Slice a => HEq (s.read y) y)
    (Slice.exact_full _ p.covers)).mpr (Slice.read_full _ _)

theorem prim_size (p : P a b) (t : Term P Γ a) (s : List Ty) :
    (compileCode (.prim p t) s).instructions = (compileCode t s).instructions + 1 :=
  Program.instructions_append _ _

def Built.invoke (q : Q a b) (e : Slice b) (p : Built r t (Slice.full a) x i) :
    Built r (.prim (r.back q) t) e x i where
  shape := Slice.full b
  covers := e.top
  term := changeResult (Slice.ty_full b).symm (.prim q p.get)
  result := by
    intro A g ρ
    apply eq_of_heq
    refine (change_eval _ _ _ _).trans ?_
    refine HEq.trans ?_ (Slice.read_full b _).symm
    exact heq_of_eq (congrArg (g (r.back q)) (p.get_eval g ρ))
  charge f := by
    simp only [result_cost, bodyCost, get]
    exact Nat.add_le_add_right (p.charge f) _
  steps s := by
    rw [change_steps, prim_size, get, change_steps, prim_size]
    refine (Nat.add_le_add_right (p.steps s) 1).trans ?_
    omega

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

structure Filler (Q : Ty → Ty → Type) (Γ : Ctx) (d : Slice a) where
  term : Term Q Γ d.ty
  value : ∀ {A : Type} (g : Algebra Q A) (ρ : Val A (context Γ)) (w : Val A a),
    eval g term ρ = d.read w
  calls : ∀ (f : {a b : Ty} → Q a b → Nat), bodyCost f term = 0
  steps : ∀ s, (compileCode term s).instructions = 1 + reserve d.ty

def fill (Q : Ty → Ty → Type) (Γ : Ctx) :
    {a : Ty} → (d : Slice a) → d.Ready (absent a) → Filler Q Γ d
  | _, .atom, h => False.elim (by contradiction)
  | _, .one, _ => ⟨.unit, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _, .left d, h =>
    let p := fill Q Γ d h
    ⟨p.term, fun g ρ w => p.value g ρ w.1, p.calls, p.steps⟩
  | _, .right d, h =>
    let p := fill Q Γ d h
    ⟨p.term, fun g ρ w => p.value g ρ w.2, p.calls, p.steps⟩
  | _, .both d e, h =>
    let p := fill Q Γ d h.1
    let q := fill Q Γ e h.2
    ⟨.pair p.term q.term, fun g ρ w => Prod.ext (p.value g ρ w.1) (q.value g ρ w.2),
      fun f => by erw [bodyCost, p.calls, q.calls], fun s => by
        erw [pair_size, p.steps, q.steps, Slice.ty, reserve]
        omega⟩

def replace (r : Route P Q) (p : P a b) (t : Term P Γ a) (e : Slice b)
    (h : e.Ready (absent b)) (bad : r.Total → m = full (context Γ) → False) :
    Plan r (.prim p t) m e where
  need := Frame.empty Γ
  legal := Frame.ready_empty _
  extra := reserve e.ty - 1
  free ht he := (bad ht he).elim
  build z _ :=
    let u := fill Q z.target e h
    ⟨e, e.refl, u.term, fun g ρ => u.value _ _ _, fun f => by
      exact (u.calls _).le.trans (Nat.zero_le _), fun s => by
      refine (u.steps s).le.trans ?_
      rw [prim_size]
      have := at_least_one t s
      omega⟩

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

def primitive (p : P a b) (l : Analysis r t m) :
    Analysis r (.prim p t) m where
  mark := r.marks p l.mark
  correct := by rw [l.correct]; rfl
  plan e h := by
    by_cases ok : ((r.take p).isSome && (collect a l.mark).isSome) = true
    · obtain ⟨hp, ht⟩ := Bool.and_eq_true _ _ |>.mp ok
      match eq : r.take p with
      | none => simp [eq] at hp
      | some q =>
        let w := l.plan (Slice.full a) (by rw [accepted _ ht]; exact Slice.all_ready _)
        refine ⟨w.need, w.legal, w.extra, w.free, fun z hz => ?_⟩
        exact (r.sound p q eq) ▸ (w.build z hz).invoke q e
    · apply replace r p t e
      · simpa only [Route.marks, ite_eq_right ok] using h
      · intro g hm
        apply ok
        rw [g p, l.correct, hm, r.complete g]
        unfold full
        rw [collect_some]
        rfl

def analyze (r : Route P Q) : {Γ : Ctx} → {a : Ty} → (t : Term P Γ a) →
    (m : Mask (context Γ)) → Analysis r t m
  | _, _, .var v, m => ⟨lookup v m, rfl, fun _ => variablePlan r v⟩
  | _, _, .unit, _ => ⟨(), rfl, fun d _ => unitPlan r d⟩
  | _, _, .pair t u, m =>
    let p := analyze r t m
    let q := analyze r u m
    ⟨(p.mark, q.mark), Prod.ext p.correct q.correct, pairPlan p q⟩
  | _, _, .fst t, m =>
    let p := analyze r t m
    ⟨p.mark.1, congrArg Prod.fst p.correct, fun d h => (p.plan (.left d) h).fst⟩
  | _, _, .snd t, m =>
    let p := analyze r t m
    ⟨p.mark.2, congrArg Prod.snd p.correct, fun d h => (p.plan (.right d) h).snd⟩
  | _, _, .letE t v, m =>
    let p := analyze r t m
    let q := analyze r v (m, p.mark)
    ⟨q.mark, q.correct.trans (congrArg (fun z => eval r.marks v (m, z)) p.correct),
      fun d h => binding p (q.plan d h)⟩
  | _, _, .prim p t, m => primitive p (analyze r t m)

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

def outer (a : Ty) : Frame [a] := (some (Slice.full a), ())

theorem outer_fits (y : Frame [a]) : Frame.Fits y (outer a) := by
  obtain ⟨_|s, _⟩ := y
  · exact ⟨True.intro, True.intro⟩
  · exact ⟨s.top, True.intro⟩

structure Output (r : Route P Q) (t : Term P [a] b) where
  code : Term Q [a] b
  extra : Nat
  free : r.Total → extra = 0
  result : ∀ {A : Type} (g : Algebra P A) (v : Val A a),
    eval (r.op g) code ((), v) = eval g t ((), v)
  charge : ∀ (f : {a b : Ty} → P a b → Nat),
    bodyCost (r.price f) code ≤ bodyCost f t
  steps : ∀ s, (compileCode code s).instructions ≤ (compileCode t s).instructions + extra

theorem input_steps (t : Term P [a] c) (h : a = b) (s : List Ty) :
    (compileCode (changeInput h t) s).instructions = (compileCode t s).instructions := by
  cases h; rfl

def finish (r : Route P Q) (t : Term P [a] b)
    (h : eval r.marks t ((), full a) = full b) : Output r t := by
  let l := analyze r t ((), full a)
  let p := l.plan (Slice.full b) (by rw [l.correct, h]; exact Slice.all_ready b)
  let u := p.build (outer a) (outer_fits _)
  refine ⟨changeInput (Slice.ty_full a) u.get, p.extra, fun g => p.free g rfl, ?_, ?_, ?_⟩
  · intro A g v
    exact (input_eval _ _ _ _ v (Slice.read_full a v)).trans (u.get_eval g ((), v))
  · intro f
    erw [input_cost, Built.get, result_cost]
    exact u.charge f
  · intro s
    erw [input_steps, Built.get, change_steps]
    exact u.steps s

def cleanup (t : Term P [a] b) : Output (clean P) t :=
  finish _ t ((clean P).complete (fun _ => rfl) t)

theorem direct_marks (k : Policy P) :
    @Route.marks _ _ (direct k) = @partialOp _ _ k trivialOp := by
  funext a b p z
  unfold Route.marks partialOp direct
  by_cases h : k a b p = true
  · cases collect a z <;> simp [h, trivialOp, full]
  · simp [h]

def narrowCode (k : Policy P) (t : Term P [a] b) (h : check k t) : Output (direct k) t :=
  finish _ t (by rw [direct_marks]; exact accepted _ h)

variable (k : Policy P) (s : List Ty)

theorem Output.dispatch {t : Term P [a] b} (p : Output r t) :
    Traversal.calls (compileCode p.code s) ≤ Traversal.calls (compileCode t s) := by
  unfold compileCode
  rw [Traversal.calls_compile, Traversal.calls_compile]
  exact p.charge (fun _ => 1)

theorem cleanup_steps (t : Term P [a] b) :
    (compileCode (cleanup t).code s).instructions ≤ (compileCode t s).instructions := by
  have g := (cleanup t).steps s
  rw [(cleanup t).free (fun _ => rfl), Nat.add_zero] at g
  exact g

variable (source : Term P [a] b) (h : check k source)

theorem recoded : Implements k source (narrowCode k source h).code :=
  fun _ g y => (narrowCode k source h).result g y

theorem after_compact : Implements k source (cleanup (compact k source h)).code :=
  fun _ g y => ((cleanup (compact k source h)).result (restrict k g) y).trans
    (compact_sound k source h _ g y)

theorem executes {u : Term (Allowed k) [a] b} (ok : Implements k source u)
    (g : Algebra (Allowed k) A) (v : Val A a) (z : Stack A s) :
    let y := run g (compileCode u s) (((), v), z)
    collect b (eval (partialOp k g) source ((), mapVal some a v)) = some y.1 ∧ y.2 = z := by
  dsimp only
  rw [compileCode_correct]
  exact ⟨ok.collect_eq g v, rfl⟩

theorem compare (g : Algebra (Allowed k) A) (v : Val A a) (z : Stack A s) :
    run g (compileCode (narrowCode k source h).code s) (((), v), z) =
      run g (compileCode (cleanup (compact k source h)).code s) (((), v), z) := by
  rw [compileCode_correct, compileCode_correct]
  exact congrArg (fun y => (y, z)) (Option.some.inj
    (((recoded k source h).collect_eq g v).symm.trans ((after_compact k source h).collect_eq g v)))

end FirstOrderCompiler.Support.Demand
