import Examples.PacketMachine

/-! Two consumers that demand less than a full tree of marks. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index)

variable {Γ : Ctx}

/-- Interpret the selected old fragment, asking for its optional operation
only on runs that actually use it. -/
def onDemand (p : Plan Source Γ) (ρ : Env Γ) (A : Algebra)
    (need : p.ran ρ = true → Handler A) : A.Carrier Γ :=
  localRun (p.select ρ) A (fun h => need ((p.ran_eq ρ).trans h))

theorem onDemand_eq (p : Plan Source Γ) (ρ : Env Γ) (E : Extended) :
    p.onDemand ρ E.toAlgebra (fun _ => E.request) = (p.select ρ).run E :=
  localRun_eq _ _

/-- Build a monitor for the executed mark only. A constant monitor
does not evaluate the indices, binders or guards. -/
inductive Monitor (Γ : Ctx)
  | fixed (b : Bool)
  | inspect (test : Env Γ → Bool)

namespace Monitor

def read : Monitor Γ → Env Γ → Bool
  | .fixed b, _ => b
  | .inspect test, ρ => test ρ

def under (x : Index Γ) : Monitor (.base :: Γ) → Monitor Γ
  | .fixed b => .fixed b
  | .inspect test => .inspect fun ρ => test (ρ,eval denote x ρ)

def branch (x : Index Γ) (y n : Monitor Γ) : Monitor Γ :=
  match y,n with
  | .fixed a,.fixed b =>
    if a = b then .fixed a else .inspect fun ρ => if active x ρ then a else b
  | _,_ => .inspect fun ρ => if active x ρ then y.read ρ else n.read ρ

theorem read_under (x : Index Γ) (m : Monitor (.base :: Γ)) (ρ : Env Γ) :
    (m.under x).read ρ = m.read (ρ,eval denote x ρ) := by cases m <;> rfl

theorem read_branch (x : Index Γ) (y n : Monitor Γ) (ρ : Env Γ) :
    (branch x y n).read ρ = if active x ρ then y.read ρ else n.read ρ := by
  cases y <;> cases n <;> try rfl
  rename_i a b
  cases a <;> cases b <;> simp [branch,read]

end Monitor

def monitor : {G : Ctx} → Plan Source G → Monitor G
  | _, .leaf a => .fixed a.requested
  | _, .bind x p => .under x (monitor p)
  | _, .branch x p q => .branch x (monitor p) (monitor q)

theorem monitor_correct (p : Plan Source Γ) (ρ : Env Γ) :
    p.monitor.read ρ = p.ran ρ := by
  induction p with
  | leaf => rfl
  | bind _ _ ih => rw [monitor,Monitor.read_under,ran,ih]
  | branch _ _ _ ih jh => rw [monitor,Monitor.read_branch,ran,ih,jh]

end SquareKit.FinalPacket.Origin.Plan
