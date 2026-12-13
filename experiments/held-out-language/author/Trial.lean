import SquareKit.FirstOrderDisplay

/-! Triangular weaving drafts. A crossing is the parity of a count. -/
namespace Weaving
open FirstOrderCompiler FirstOrderCompiler.Display
open FirstOrderCompiler.Term (Sub subst liftSub)

inductive Op : Ty → Ty → Type where
  | lit (n : Nat) : Op .unit .base
  | add : Op (.prod .base .base) .base
  | parity : Op .base .base

def meaning : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .lit n, _ => n
  | _, _, .add, (x, y) => x + y
  | _, _, .parity, x => x % 2

variable {Γ Δ Θ : Ctx}
abbrev Count (Γ : Ctx) := Term Op Γ .base

def lit (n : Nat) : Count Γ := .prim (.lit n) .unit
def add (x y : Count Γ) : Count Γ := .prim .add (.pair x y)
def width : Count (.base :: Γ) := add (.var .here) (lit 1)

variable {G : Display Op Γ} {D : Display Op Δ} {T : Display Op Θ}

/-- The base judgment. Even counts put warp on top. -/
def crossing (G : Display Op Γ) (u : Count Γ) : Section meaning G (lit 2) where
  body := .prim .parity u
  valid x := Nat.mod_lt _ (by decide : 0 < 2)

/-- A wedge binds a row, then a column whose range depends on that row. -/
structure Wedge (G : Display Op Γ) where
  height : Count Γ
  body : Count (.base :: .base :: Γ)

namespace Wedge

def cells (w : Wedge G) := crossing ((G.extend w.height).extend width) w.body

def reindex (w : Wedge G) (s : Map meaning D G) : Wedge D :=
  ⟨subst s.raw w.height, subst ((s.lift w.height).lift width).raw w.body⟩

theorem cells_reindex (w : Wedge G) (s : Map meaning D G) :
    (w.reindex s).cells = w.cells.reindex ((s.lift w.height).lift width) := rfl

theorem reindex_ident (w : Wedge G) : w.reindex (Map.ident G) = w := by
  change Wedge.mk (subst Sub.ident w.height) (subst (liftSub (liftSub Sub.ident)) w.body) = w
  rw [Term.liftSub_ident, Term.liftSub_ident, Term.subst_ident, Term.subst_ident]

theorem reindex_comp (w : Wedge G) (s : Map meaning D G) (t : Map meaning T D) :
    (w.reindex s).reindex t = w.reindex (s.comp t) := by
  change Wedge.mk (subst t.raw (subst s.raw w.height))
    (subst (liftSub (liftSub t.raw)) (subst (liftSub (liftSub s.raw)) w.body)) = _
  rw [Term.subst_comp, Term.subst_comp, Term.liftSub_comp, Term.liftSub_comp]
  rfl

abbrev Draft (A : Type) := (h : Nat) × ((i : Fin h) → Fin (i.val + 1) → A)

variable {A B C : Type}

def map (f : A → B) (d : Draft A) : Draft B := ⟨d.1, fun i j => f (d.2 i j)⟩

def atCell (w : Wedge G) (x : Point meaning G)
    (i : Fin (eval meaning w.height x.val)) (j : Fin (i.val + 1)) :
    Point meaning ((G.extend w.height).extend width) :=
  ⟨((x.val, i.val), j.val), ⟨x.property, i.isLt⟩, j.isLt⟩

/-- An interpretation supplies an action at either kind of crossing. -/
def run (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G) : Draft A :=
  ⟨eval meaning w.height x.val, fun i j => m (w.cells.read (w.atCell x i j))⟩

theorem read_run (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G)
    (i : Fin (eval meaning w.height x.val)) (j : Fin (i.val + 1)) :
    (run m w x).2 i j =
      m ⟨eval meaning w.body ((x.val, i.val), j.val) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

private theorem draft_ext {d e : Draft A} (he : d.1 = e.1)
    (hc : ∀ (i : Nat) (p : i < d.1) (q : i < e.1) (j : Fin (i + 1)),
      d.2 ⟨i, p⟩ j = e.2 ⟨i, q⟩ j) : d = e := by
  rcases d with ⟨n, d⟩
  rcases e with ⟨k, e⟩
  change n = k at he
  subst k
  exact congrArg (Sigma.mk n) (funext fun i => funext (hc i.val i.isLt i.isLt))

theorem run_reindex (m : Fin 2 → A) (w : Wedge G) (s : Map meaning D G)
    (x : Point meaning D) : run m (w.reindex s) x = run m w (s.act x) := by
  refine draft_ext (Sub.eval_substitution meaning s.raw w.height x.val) ?_
  intro i p q j
  apply congrArg m
  apply Fin.ext
  change eval meaning (subst (liftSub (liftSub s.raw)) w.body) ((x.val, i), j.val) % 2 =
    eval meaning w.body ((Sub.pull meaning s.raw x.val, i), j.val) % 2
  rw [Sub.eval_substitution, Sub.pull_lift, Sub.pull_lift]

/-- The only local law for a change of crossing instructions. -/
def Preserves (m : Fin 2 → A) (n : Fin 2 → B) (f : A → B) : Prop :=
  ∀ b, f (m b) = n b

variable {m : Fin 2 → A} {n : Fin 2 → B} {o : Fin 2 → C} {f : A → B} {g : B → C}

theorem Preserves.comp (hg : Preserves n o g) (hf : Preserves m n f) :
    Preserves m o (g ∘ f) :=
  fun b => (congrArg g (hf b)).trans (hg b)

theorem Preserves.run_map (hf : Preserves m n f) (w : Wedge G) (x : Point meaning G) :
    map f (run m w x) = run n w x :=
  congrArg (Sigma.mk _) (funext fun i => funext fun j => hf (w.cells.read (w.atCell x i j)))

theorem Preserves.run_map_reindex (hf : Preserves m n f) (w : Wedge G)
    (s : Map meaning D G) (x : Point meaning D) :
    map f (run m (w.reindex s) x) = run n w (s.act x) :=
  (hf.run_map _ _).trans (run_reindex n w s x)

end Wedge

open Wedge

inductive Thread where
  | warp
  | weft

def top (b : Fin 2) := if b.val = 0 then Thread.warp else Thread.weft
def loom (b : Fin 2) := b.val == 0
def card (b : Fin 2) : Option Unit := if b.val = 1 then none else some ()

def raiseWarp : Thread → Bool
  | .warp => true
  | .weft => false

def punch (up : Bool) : Option Unit := if up then some () else none

theorem raiseWarp_preserves : Preserves top loom raiseWarp := by
  intro b
  by_cases h : b.val = 0 <;> simp [top, loom, raiseWarp, h]

theorem punch_preserves : Preserves loom card punch := by
  rintro ⟨b, h⟩
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl <;> rfl

def input : Display Op [.base] := .input

def change (t : Count [.base]) : Map meaning input input :=
  ⟨Sub.pair Sub.terminal t, fun _ => trivial⟩

def shift := change (add (.var .here) (lit 1))
def twice := change (add (.var .here) (.var .here))
def point (x : Nat) : Point meaning input := ⟨((), x), trivial⟩

def sample : Wedge input :=
  ⟨.var .here, add (add (.var (.there (.there .here))) (.var (.there .here))) (.var .here)⟩

def forward := (sample.reindex shift).reindex twice
def reverse := (sample.reindex twice).reindex shift

theorem forward_eq : forward = sample.reindex (shift.comp twice) :=
  sample.reindex_comp shift twice

theorem reverse_eq : reverse = sample.reindex (twice.comp shift) :=
  sample.reindex_comp twice shift

theorem heights (x : Nat) :
    (run top forward (point x)).1 = x + x + 1 ∧
    (run top reverse (point x)).1 = (x + 1) + (x + 1) := ⟨rfl, rfl⟩

theorem different_heights (x : Nat) :
    (run top forward (point x)).1 ≠ (run top reverse (point x)).1 := by
  rw [(heights x).1, (heights x).2]
  omega

theorem empty : (run top sample (point 0)).1 = 0 := rfl

/-- Read the repair location in any complete draft. -/
def repair {A : Type} (d : Draft A) (h : 2 < d.1) : A :=
  d.2 ⟨2, h⟩ ⟨1, (by decide : 1 < 3)⟩

theorem choices :
    repair (run top forward (point 1)) (by decide) = .warp ∧
    repair (run top reverse (point 1)) (by decide) = .weft := ⟨rfl, rfl⟩

theorem decisions :
    repair (run loom forward (point 1)) (by decide) = true ∧
    repair (run loom reverse (point 1)) (by decide) = false := ⟨rfl, rfl⟩

/-- The main repair formula is symmetric in row and column. Check them separately too. -/
theorem distinct_slots :
    repair (run loom ((Wedge.mk (G := input) (.var .here) (.var (.there .here))).reindex
      (shift.comp twice)) (point 1)) (by decide) = true ∧
    repair (run loom ((Wedge.mk (G := input) (.var .here) (.var .here)).reindex
      (shift.comp twice)) (point 1)) (by decide) = false := ⟨rfl, rfl⟩

def estimate (_ : Fin 2) := ()
def erase (_ : Bool) := ()

theorem size_preserved (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map erase (run loom (w.reindex s) x) = run estimate w (s.act x) :=
  Preserves.run_map_reindex (m := loom) (n := estimate) (f := erase) (fun _ => rfl) w s x

/-- Even given the complete family of row widths, no decoder recovers the lift. -/
theorem no_repair :
    ¬ ∃ read : Draft Unit → Bool, ∀ (w : Wedge input) (h : 2 < (run loom w (point 1)).1),
      read (run estimate w (point 1)) = repair (run loom w (point 1)) h := by
  rintro ⟨read, ok⟩
  have up := ok forward (by decide)
  have down := ok ⟨lit 3, lit 1⟩ (by decide)
  exact Bool.false_ne_true (down.symm.trans up)

end Weaving
