import Examples.PacketPlan

/-! A target tree and its ordered marks determine the entire source.
A selected target and one mark determine just the selected source. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index Target)

variable {Γ Δ : Ctx}

/-- In-order marks on leaves. Their addresses use the original plan shape. -/
def positions : {G : Ctx} → Plan Source G → List Bool
  | _, .leaf a => [a.requested]
  | _, .bind _ p => positions p
  | _, .branch _ p q => positions p ++ positions q

theorem positions_adjust (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) :
    (p.adjust s).positions = p.positions := by
  unfold adjust
  induction p generalizing Δ with
  | leaf => rfl
  | bind _ _ ih => exact ih _
  | branch _ _ _ ih jh => exact congrArg₂ List.append (ih _) (jh _)

theorem same_length {p q : Plan Source Γ} (e : p.emit = q.emit) :
    p.positions.length = q.positions.length := by
  unfold emit at e
  induction p with
  | leaf => cases q <;> simp [map] at e; rfl
  | bind _ _ ih =>
    cases q <;> simp [map] at e
    exact ih e.2
  | branch _ _ _ ih jh =>
    cases q <;> simp [map] at e
    simp only [positions,List.length_append,ih e.2.1,jh e.2.2]

theorem reconstruct {p q : Plan Source Γ} (e : p.emit = q.emit) (h : p.positions = q.positions) :
    p = q := by
  unfold emit at e
  induction p with
  | leaf a =>
    cases q <;> simp [map] at e
    rename_i b
    simp only [positions,List.cons.injEq,and_true] at h
    have r : payload a = payload b := Prod.ext e (by simp only [payload,recording,h])
    exact congrArg leaf (payload_injective r)
  | bind _ _ ih =>
    cases q <;> simp [map] at e
    exact congrArg₂ bind e.1 (ih e.2 h)
  | branch x p r ih jh =>
    cases q <;> simp [map] at e
    rename_i y a b
    have n : p.positions.length = a.positions.length :=
      same_length (p := p) (q := a) e.2.1
    have parts := List.append_inj h n
    rw [ih e.2.1 parts.1,jh e.2.2 parts.2,e.1]

/-- Was the selected operation requested? This never constructs a packet. -/
def ran : {G : Ctx} → Plan Source G → Env G → Bool
  | _, .leaf a, _ => a.requested
  | _, .bind x p, ρ => ran p (ρ,eval denote x ρ)
  | _, .branch x p q, ρ => if active x ρ then ran p ρ else ran q ρ

theorem ran_eq (p : Plan Source Γ) (ρ : Env Γ) :
    p.ran ρ = (p.select ρ).requested := by
  unfold select
  induction p with
  | leaf => rfl
  | bind _ _ ih => exact ih _
  | branch _ _ _ ih jh => simp only [pick,ran,ih,jh]; split <;> rfl

theorem ran_adjust (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (p.adjust s).ran ρ = p.ran (Term.Sub.pull denote s ρ) := by
  rw [ran_eq, select_adjust, ran_eq]
  rfl

theorem picked_iff (p q : Plan Source Γ) (ρ : Env Γ) :
    p.select ρ = q.select ρ ↔
      p.emit.pick (fun x t => .letE x t) ρ = q.emit.pick (fun x t => .letE x t) ρ ∧
      p.ran ρ = q.ran ρ := by
  rw [emit_select,emit_select,ran_eq,ran_eq]
  refine ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,fun ⟨t,b⟩ => payload_injective (Prod.ext t ?_)⟩
  simp only [payload,recording,b]

end SquareKit.FinalPacket.Origin.Plan
