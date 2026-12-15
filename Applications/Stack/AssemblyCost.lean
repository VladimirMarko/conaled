import SquareKit.FirstOrderProjection
import Applications.Stack.Uniform

/-! The ordinary backend visits the left spine at every append. Count those
visits separately from the length of the final program. -/
namespace StackMachine.Assembly
open FirstOrderCompiler SquareKit

structure Work where
  size : Nat
  visits : Nat
  deriving Repr

namespace Work

def skip : Work := ⟨0,0⟩
def one : Work := ⟨1,0⟩

def comp (g f : Work) : Work :=
  ⟨f.size + g.size,f.visits + g.visits + f.size⟩

def first (f : Work) : Work := ⟨f.size + 2,f.visits + f.size⟩

def second (f : Work) := comp one (comp (first f) one)

def pair (f g : Work) := comp (first f) (comp (second g) one)

theorem pair_eq (f g : Work) :
    pair f g = ⟨f.size + g.size + 7,f.visits + g.visits + f.size + 3*g.size + 10⟩ := by
  simp only [pair,second,first,comp,one]
  congr 1 <;> omega

def count (P : Ty → Ty → Type) : Target P where
  Hom _ _ := Work
  ident := skip
  comp := comp
  terminal := one
  fst := one
  snd := one
  pair := pair
  primitive _ := one

end Work

variable {P : Ty → Ty → Type} {a b c : Ty}

/-- Account for the two sites that append code, composition and first.
The stored length is exact even on the longer stack inside first. -/
structure Meter (P : Ty → Ty → Type) (a b : Ty) where
  block : Certified P unitMeaning a b
  work : Work
  exactSize : ∀ s, (block.code s).instructions = work.size

namespace Meter

def comp (g : Meter P b c) (f : Meter P a b) : Meter P a c :=
  ⟨g.block.comp f.block, g.work.comp f.work, fun s =>
    (Program.instructions_append _ _).trans (congrArg₂ Nat.add (f.exactSize s) (g.exactSize s))⟩

def first (f : Meter P a b) (c : Ty) : Meter P (.prod a c) (.prod b c) :=
  ⟨f.block.first c,f.work.first,by
    intro s
    simp only [Certified.first,Program.instructions,Program.instructions_append,f.exactSize]
    simp only [Work.first]; omega⟩

def swap (a b : Ty) : Meter P (.prod a b) (.prod b a) :=
  ⟨Certified.swap a b,.one,fun _ => rfl⟩

def second (f : Meter P a b) (c : Ty) : Meter P (.prod c a) (.prod c b) :=
  comp (swap b c) (comp (first f c) (swap c a))

def pair (f : Meter P a b) (g : Meter P a c) : Meter P a (.prod b c) :=
  comp (first f c) (comp (second g a) ⟨Certified.dup a,.one,fun _ => rfl⟩)

def instrument (P : Ty → Ty → Type) : Target P where
  Hom := Meter P
  ident := ⟨Certified.ident _,.skip,fun _ => rfl⟩
  comp := comp
  terminal := ⟨Certified.terminal _,.one,fun _ => rfl⟩
  fst := ⟨Certified.fst _ _,.one,fun _ => rfl⟩
  snd := ⟨Certified.snd _ _,.one,fun _ => rfl⟩
  pair := pair
  primitive p := ⟨Certified.primitive p,.one,fun _ => rfl⟩

theorem block_eq (t : Term P Γ a) :
    (compile (instrument P) t).block = compile (target P unitMeaning) t :=
  FirstOrderNaturality.map_compile (instrument P) (target P unitMeaning) block
    ⟨by intros; subst_vars; rfl,rfl,fun _ _ => rfl⟩
    ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩ t

theorem work_eq (t : Term P Γ a) :
    (compile (instrument P) t).work = compile (Work.count P) t :=
  FirstOrderNaturality.map_compile (instrument P) (Work.count P) work
    ⟨by intros; subst_vars; rfl,rfl,fun _ _ => rfl⟩
    ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩ t

end Meter

/-- Project just the work, without materializing any programs. -/
def estimate (t : Term P Γ a) : Work := compile (Work.count P) t

theorem estimate_size (t : Term P Γ a) (s : List Ty) :
    (compileCode t s).instructions = (estimate t).size := by
  unfold compileCode estimate
  rw [← Meter.block_eq,← Meter.work_eq]
  exact Meter.exactSize _ _

end StackMachine.Assembly

namespace StackMachine.Assembly
open FirstOrderCompiler
variable {P : Ty → Ty → Type}

/-- Charge the cons case of every recursive append. -/
def attach : Program P a s b t → Program P b t c u → Program P a s c u × Nat
  | .nil, q => (q,0)
  | .cons i p, q =>
    let r := attach p q
    (.cons i r.1,r.2+1)

theorem attach_eq (p : Program P a s b t) (q : Program P b t c u) :
    attach p q = (p.append q,p.instructions) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [attach,ih,Program.append,Program.instructions,Nat.add_comm]

theorem Meter.comp_visits (g : Meter P b c) (f : Meter P a b) (s : List Ty) :
    (g.comp f).work.visits = f.work.visits + g.work.visits +
      (attach (f.block.code s) (g.block.code s)).2 := by
  rw [attach_eq]
  exact congrArg (f.work.visits + g.work.visits + ·) (f.exactSize s).symm

theorem Meter.first_visits (f : Meter P a b) (c : Ty) (s : List Ty) :
    (f.first c).work.visits = f.work.visits +
      (attach (f.block.code (c :: s)) (.cons .pop .nil)).2 := by
  rw [attach_eq]
  exact congrArg (f.work.visits + ·) (f.exactSize (c :: s)).symm

end StackMachine.Assembly

namespace StackMachine.Assembly
open FirstOrderCompiler
variable {P : Ty → Ty → Type}

def older : Var Γ a → Nat
  | .here => 0
  | .there v => older v + 1

/-- Count each term constructor and each binder skipped. A visit to the end
of the variable path is included with its variable occurrence. -/
def walk : Term P Γ a → Nat
  | .var v => 1 + older v
  | .unit => 1
  | .pair t u | .letE t u => walk t + walk u + 1
  | .fst t | .snd t | .prim _ t => walk t + 1

def forks : Term P Γ a → Nat
  | .var _ | .unit => 0
  | .pair t u | .letE t u => forks t + forks u + 1
  | .fst t | .snd t | .prim _ t => forks t

theorem lookup_work (v : Var Γ a) :
    compileVar (Work.count P) v = (⟨1 + older v,older v⟩ : Work) := by
  induction v with
  | here => rfl
  | there v ih =>
    change Work.comp (compileVar (Work.count P) v) .one = _
    rw [ih]
    simp only [Work.comp,Work.one,older]
    congr 1 <;> omega

theorem pair_work (t : Term P Γ a) (u : Term P Γ b) :
    estimate (.pair t u) = Work.pair (estimate t) (estimate u) := rfl

theorem let_work (t : Term P Γ a) (u : Term P (a :: Γ) b) :
    estimate (.letE t u) =
      ⟨(estimate t).size + (estimate u).size + 7,
        (estimate t).visits + (estimate u).visits + 4 * (estimate t).size + 17⟩ := by
  change Work.comp (estimate u) (.pair .skip (estimate t)) = _
  simp only [Work.pair_eq,Work.comp,Work.skip]
  congr 1 <;> omega

theorem output_size (t : Term P Γ a) :
    (estimate t).size = walk t + 6 * forks t := by
  induction t with
  | var v => exact congrArg Work.size (lookup_work (P := P) v)
  | unit => rfl
  | pair t u ih jh =>
    rw [pair_work,Work.pair_eq,walk,forks]
    dsimp only
    omega
  | letE t u ih jh =>
    rw [let_work,walk,forks]
    dsimp only
    omega
  | fst t ih | snd t ih | prim _ t ih =>
    change (estimate t).size + 1 = _
    rw [walk,forks]
    omega

end StackMachine.Assembly
