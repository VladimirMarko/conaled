import Examples.PacketDispatch

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine
open OpenPacket (Env Target)
variable {Γ : Ctx} {s : List Ty}

/-- Count just the straight-line instructions in the original host
interpreter's selected blocks. Host work is outside that tariff. -/
def blocks (s : List Ty) : {G : Ctx} → Plan Target G → Env G → Nat
  | _, .leaf a, _ => (compileCode a s).instructions
  | _, .bind x p, ρ => (compileCode x s).instructions + blocks s p (ρ,eval denote x ρ)
  | _, .branch x p q, ρ => (compileCode x s).instructions +
    if active x ρ then blocks s p ρ else blocks s q ρ

def retained : {G : Ctx} → Plan Source G → Env G → Nat
  | _, .leaf _, _ => 0
  | _, .bind x p, ρ => 1 + retained p (ρ,eval denote x ρ)
  | _, .branch x p q, ρ => if active x ρ then retained p ρ else retained q ρ

theorem overhead (p : Plan Source Γ) (ρ : Env Γ) (s : List Ty) :
    p.expense s ρ = p.emit.blocks s ρ + 4 * p.retained ρ + 5 * (p.route ρ).length + 1 := by
  unfold emit
  induction p with
  | leaf => simp [expense,blocks,retained,map,route]
  | bind x p ih =>
    simp only [expense,retain_instructions,map,blocks,retained,route,ih]
    omega
  | branch x p q ih jh =>
    simp only [expense,retain_instructions,map,blocks,retained,route,ih,jh]
    split <;> simp only [List.length_cons] <;> omega

theorem dispatch_prune (p : Plan Source Γ) (ρ : Env Γ) (z : Stack Nat s) :
    let before := (p.dispatch s).execute denote nonzero (ρ,z)
    let after := (p.prune.dispatch s).execute denote nonzero (ρ,z)
    after.1 = before.1 ∧ after.2.marks = before.2.marks := by
  simp only [dispatch_correct, prune_run, emit, ← prune_map, prune_machine, and_self]

end SquareKit.FinalPacket.Origin.Plan
