import Quotes
namespace Quotes

def embed : {V : Type} → Registers.Term V → Term V
  | _, .var v => .var v
  | _, .app .mix e => .app .mix (fun i => embed (e i))
  | _, .app .unpack e => .app .unpack (fun i => embed (e i))

theorem value_embed {V : Type} (t : Registers.Term V) (ρ : V → Nat) :
    value ρ (embed t) = Registers.value ρ t := by
  induction t with
  | var => rfl
  | app s e ih =>
    cases s <;> simp only [embed, value, Registers.value] <;> rw [ih 1, ih 0]

theorem run_embed {V : Type} (t : Registers.Term V) (ρ : V → Nat) :
    run ρ (embed t) = Registers.run ρ t := by
  rw [agree, value_embed, Registers.agree]

end Quotes
