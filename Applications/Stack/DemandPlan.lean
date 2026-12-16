import Applications.Stack.Demand

/-! Plan code once for each union of demands. A variable can carry a wider
layout than a particular read requests. Keep its layout and forget a projection
only where the corresponding pair constructor disappeared. -/

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty}

structure Route (P Q : Ty → Ty → Type) where
  back : {a b : Ty} → Q a b → P a b
  take : {a b : Ty} → P a b → Option (Q a b)
  sound : ∀ {a b} (p : P a b) (q : Q a b), take p = some q → back q = p

def direct (k : Policy P) : Route P (Allowed k) where
  back q := q.val
  take p := if h : k _ _ p then some ⟨p, h⟩ else none
  sound := by intro a b p q h; split at h <;> cases h; rfl

def clean (P : Ty → Ty → Type) : Route P P where
  back q := q
  take q := some q
  sound := by intro a b p q h; cases h; rfl

namespace Route
variable (r : Route P Q)
def Total := ∀ {a b} (p : P a b), (r.take p).isSome = true
def price (f : {a b : Ty} → P a b → Nat) : {a b : Ty} → Q a b → Nat := fun q => f (r.back q)
def op (g : Algebra P A) : Algebra Q A := fun q => g (r.back q)
def marks : Algebra P (Option Unit) := fun {a b} p m =>
  if (r.take p).isSome && (collect a m).isSome then full b else absent b

theorem complete (h : r.Total) (t : Term P Γ a) :
    eval r.marks t (full (context Γ)) = full a := by
  induction t with
  | var v =>
    induction v with
    | here => rfl
    | there v ih => exact ih
  | unit => rfl
  | pair _ _ ih jh => exact Prod.ext ih jh
  | fst _ ih => exact congrArg Prod.fst ih
  | snd _ ih => exact congrArg Prod.snd ih
  | prim p t ih =>
    rw [eval, ih]
    simp [marks, h p, full, collect_some]
  | letE t u ih jh => rw [eval, ih]; exact jh

end Route

structure Built (r : Route P Q) (t : Term P Γ a) (d : Slice a) (x : Frame Γ) (extra : Nat) where
  shape : Slice a
  covers : d.Fits shape
  term : Term Q x.target shape.ty
  result : ∀ {A : Type} (g : Algebra P A) (ρ : Val A (context Γ)),
    eval (r.op g) term (x.project ρ) = shape.read (eval g t ρ)
  charge : ∀ (f : {a b : Ty} → P a b → Nat),
    bodyCost (r.price f) term ≤ bodyCost f t
  steps : ∀ s, (compileCode term s).instructions ≤ (compileCode t s).instructions + extra

structure Plan (r : Route P Q) (t : Term P Γ a) (m : Mask (context Γ)) (d : Slice a) where
  need : Frame Γ
  legal : need.Ready m
  extra : Nat
  free : r.Total → m = full (context Γ) → extra = 0
  build : ∀ (x : Frame Γ), need.Fits x → Built r t d x extra

structure Analysis (r : Route P Q) (t : Term P Γ a) (m : Mask (context Γ)) where
  mark : Mask a
  correct : mark = eval r.marks t m
  plan : ∀ d : Slice a, d.Ready mark → Plan r t m d

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

def variablePlan (r : Route P Q) (v : Var Γ a) (h : d.Ready (lookup v m)) :
    Plan r (.var v) m d where
  need := Frame.single v d
  legal := Frame.ready_single v d m h
  extra := 0
  free _ _ := rfl
  build z hz :=
    let p := locate v d z hz
    ⟨p.shape, p.covers, .var p.slot, fun _ => p.reads, fun _ => le_rfl, p.cost P Q⟩

def unitPlan (r : Route P Q) (d : Slice .unit) : Plan r (.unit : Term P Γ .unit) m d :=
  match d with
  | .one => ⟨Frame.empty Γ, Frame.ready_empty m, 0, fun _ _ => rfl,
      fun _ _ => ⟨.one, True.intro, .unit, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩⟩

theorem pair_size (t : Term P Γ a) (u : Term P Γ b) (s : List Ty) :
    (compileCode (.pair t u) s).instructions =
      (compileCode t s).instructions + (compileCode u s).instructions + 7 :=
  (uniform_compile unitMeaning t).pair_instructions (uniform_compile unitMeaning u) s

def Built.left (p : Built r t d x i) (u : Term P Γ b) :
    Built r (.pair t u) (.left d) x i where
  shape := .left p.shape
  covers := p.covers
  term := p.term
  result := fun g ρ => p.result g ρ
  charge f := (p.charge f).trans (Nat.le_add_right _ _)
  steps s := by rw [pair_size]; refine (p.steps s).trans ?_; omega

def Built.right (t : Term P Γ a) (p : Built r u e x i) :
    Built r (.pair t u) (.right e) x i where
  shape := .right p.shape
  covers := p.covers
  term := p.term
  result := fun g ρ => p.result g ρ
  charge f := (p.charge f).trans (Nat.le_add_left _ _)
  steps s := by rw [pair_size]; refine (p.steps s).trans ?_; omega

def Built.pair (p : Built r t d x i) (q : Built r u e x j) :
    Built r (.pair t u) (.both d e) x (i+j) where
  shape := .both p.shape q.shape
  covers := ⟨p.covers, q.covers⟩
  term := .pair p.term q.term
  result := fun g ρ => Prod.ext (p.result g ρ) (q.result g ρ)
  charge f := Nat.add_le_add (p.charge f) (q.charge f)
  steps s := by
    refine (pair_size p.term q.term s).le.trans ?_
    rw [pair_size t u s]
    have hp := p.steps s
    have hq := q.steps s
    omega

def pairPlan (l : Analysis r t m) (p : Analysis r u m) :
    (w : Slice (.prod a b)) → w.Ready (l.mark, p.mark) → Plan r (.pair t u) m w
  | .left d, h =>
    let y := l.plan d h
    ⟨y.need, y.legal, y.extra, y.free, fun z hz => (y.build z hz).left u⟩
  | .right e, h =>
    let y := p.plan e h
    ⟨y.need, y.legal, y.extra, y.free, fun z hz => (y.build z hz).right t⟩
  | .both d e, h =>
    let y := l.plan d h.1
    let v := p.plan e h.2
    ⟨y.need.join v.need, Frame.ready_join _ _ _ y.legal v.legal, y.extra+v.extra,
      fun g a => by rw [y.free g a, v.free g a], fun z hz =>
      let both := (Frame.parts _ _ _).mp hz
      (y.build z both.1).pair (v.build z both.2)⟩

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

variable {w : Term P Γ (.prod a b)}

theorem fst_size (w : Term P Γ (.prod a b)) (s : List Ty) :
    (compileCode (.fst w) s).instructions = (compileCode w s).instructions + 1 :=
  Program.instructions_append _ _

theorem snd_size (w : Term P Γ (.prod a b)) (s : List Ty) :
    (compileCode (.snd w) s).instructions = (compileCode w s).instructions + 1 :=
  Program.instructions_append _ _

def Built.fst : Built r w (.left d) x i → Built r (.fst w) d x i
  | ⟨.left l, h, c, v, f, g⟩ => ⟨l, h, c, v, f, fun s => by
    rw [fst_size]; refine (g s).trans ?_; omega⟩
  | ⟨.right _, h, _, _, _, _⟩ => False.elim h
  | ⟨.both l _, h, c, v, f, g⟩ => ⟨l, h, .fst c, fun op ρ => congrArg Prod.fst (v op ρ), f, fun s => by
    refine (fst_size c s).le.trans ?_
    rw [fst_size w s]; refine (Nat.add_le_add_right (g s) 1).trans ?_; omega⟩

def Built.snd : Built r w (.right e) x i → Built r (.snd w) e x i
  | ⟨.left _, h, _, _, _, _⟩ => False.elim h
  | ⟨.right l, h, c, v, f, g⟩ => ⟨l, h, c, v, f, fun s => by
    rw [snd_size]; refine (g s).trans ?_; omega⟩
  | ⟨.both _ l, h, c, v, f, g⟩ => ⟨l, h, .snd c, fun op ρ => congrArg Prod.snd (v op ρ), f, fun s => by
    refine (snd_size c s).le.trans ?_
    rw [snd_size w s]; refine (Nat.add_le_add_right (g s) 1).trans ?_; omega⟩

def Plan.fst (p : Plan r w m (.left d)) : Plan r (.fst w) m d :=
  ⟨p.need, p.legal, p.extra, p.free, fun z h => (p.build z h).fst⟩

def Plan.snd (p : Plan r w m (.right e)) : Plan r (.snd w) m e :=
  ⟨p.need, p.legal, p.extra, p.free, fun z h => (p.build z h).snd⟩

end FirstOrderCompiler.Support.Demand

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler FirstOrderRelations

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {r : Route P Q}
variable {m : Mask (context Γ)} {x : Frame Γ} {t : Term P Γ a} {u : Term P Γ b}
variable {d : Slice a} {e : Slice b} {i j : Nat}

variable {v : Term P (a :: Γ) b}

theorem let_size (t : Term P Γ a) (v : Term P (a :: Γ) b) (s : List Ty) :
    (compileCode (.letE t v) s).instructions =
      (compileCode t s).instructions + (compileCode v s).instructions + 7 := by
  unfold compileCode
  rw [instructions_letE]
  omega

def Built.drop (t : Term P Γ a) (q : Built r v e (none, x) j) :
    Built r (.letE t v) e x j where
  shape := q.shape
  covers := q.covers
  term := q.term
  result := fun g ρ => q.result g (ρ, eval g t ρ)
  charge f := (q.charge f).trans (Nat.le_add_left _ _)
  steps s := by rw [let_size]; refine (q.steps s).trans ?_; omega

def Built.bind (p : Built r t d x i) (q : Built r v e (some p.shape, x) j) :
    Built r (.letE t v) e x (i+j) where
  shape := q.shape
  covers := q.covers
  term := .letE p.term q.term
  result := by
    intro A g ρ
    refine Eq.trans ?_ (q.result g (ρ, eval g t ρ))
    exact congrArg (fun z => eval (r.op g) q.term (x.project ρ, z)) (p.result g ρ)
  charge f := Nat.add_le_add (p.charge f) (q.charge f)
  steps s := by
    refine (let_size p.term q.term s).le.trans ?_
    rw [let_size t v s]
    refine (Nat.add_le_add_right (Nat.add_le_add (p.steps s) (q.steps s)) 7).trans ?_
    omega

def binding (p : Analysis r t m) :
    Plan r v (m, p.mark) e → Plan r (.letE t v) m e
  | ⟨(none, y), ok, j, free, build⟩ =>
    ⟨y, ok.2, j, fun h g => free h (Prod.ext g (p.correct.trans (by rw [g, r.complete h]; rfl))),
      fun z hz => (build (none, z) ⟨True.intro, hz⟩).drop t⟩
  | ⟨(some d, y), ok, j, free, build⟩ =>
    let u := p.plan d ok.1
    ⟨u.need.join y, Frame.ready_join _ _ _ u.legal ok.2, u.extra+j,
      fun h g => by
        rw [u.free h g, free h (Prod.ext g (p.correct.trans (by rw [g, r.complete h]; rfl)))],
      fun z hz =>
        let both := (Frame.parts _ _ _).mp hz
        let value := u.build z both.1
        value.bind (build (some value.shape, z) ⟨value.covers, both.2⟩)⟩

end FirstOrderCompiler.Support.Demand
