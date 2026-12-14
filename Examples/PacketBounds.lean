import Examples.PacketMonitor
import Examples.PacketOriginControls

/-! Information required before and after a choice of input. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index Target)
open Late (One)

variable {Γ : Ctx}
def tagged (b : Bool) (x : Index Γ) : Source Γ :=
  if b then .request x else implicitChoice x

theorem mark_tagged (b : Bool) (x : Index Γ) : (tagged b x).requested = b := by
  cases b <;> rfl

theorem erase_tagged (b : Bool) (x : Index Γ) : (tagged b x).erase = .extra x := by
  cases b <;> rfl

def pair (a b : Bool) : Plan Source One :=
  .branch (.var .here) (.leaf (tagged a (.var .here))) (.leaf (tagged b (.var .here)))

theorem one_skeleton (a b : Bool) : (pair a b).emit = (pair false false).emit := by
  simp only [pair,emit,map,payload,recording,erase_tagged]

theorem pair_ran (a b : Bool) (n : Nat) :
    (pair a b).ran ((),n) = if n ≠ 0 then a else b := by
  cases n <;> simp only [pair,ran,mark_tagged] <;> rfl

/-- A fixed guard, two independently markable extra selections and an
encoder chosen before learning the environment. -/
def OneBit (x : Index Γ) : Prop :=
  ∃ (save : Bool → Bool → Bool) (read : Bool → Env Γ → Bool),
    ∀ a b ρ, read (save a b) ρ = if active x ρ then a else b

private theorem two_live {x : Index Γ} (h : OneBit x) (u v : Env Γ)
    (y : active x u = true) (n : active x v = false) : False := by
  obtain ⟨save,read,law⟩ := h
  have inv : Function.LeftInverse (fun b => (read b u,read b v))
      (fun p : Bool × Bool => save p.1 p.2) := by
    intro p
    simp [law,y,n]
  have k := Fintype.card_le_of_injective _ inv.injective
  simp at k

theorem oneBit_iff (x : Index Γ) (ref : Env Γ) :
    OneBit x ↔ ∀ ρ, active x ρ = active x ref := by
  constructor
  · intro h ρ
    cases a : active x ρ <;> cases b : active x ref
    · rfl
    · exact (two_live h ref ρ b a).elim
    · exact (two_live h ρ ref a b).elim
    · rfl
  · intro constant
    exact ⟨fun a b => if active x ref then a else b,fun b _ => b,
      fun _ _ ρ => by rw [constant ρ]⟩

theorem no_fixed_bit :
    ¬ ∃ (save : Plan Source One → Bool) (read : Plan Target One → Bool → Nat → Bool),
      ∀ (p : Plan Source One) n, read p.emit (save p) n = p.ran ((),n) := by
  rintro ⟨save,read,h⟩
  have compress : OneBit (.var .here : Index One) := by
    refine ⟨fun a b => save (pair a b),fun b ρ => read (pair false false).emit b ρ.2,?_⟩
    rintro a b ⟨⟨⟩,n⟩
    have law := h (pair a b) n
    rw [one_skeleton,pair_ran] at law
    exact law.trans (by cases n <;> rfl)
  exact two_live compress ((),1) ((),0) rfl rfl

theorem no_run_from_target :
    ¬ ∃ read : Plan Target One → Nat → Bool,
      ∀ (p : Plan Source One) n, read p.emit n = p.ran ((),n) := by
  rintro ⟨f,h⟩
  exact no_fixed_bit ⟨fun _ => false,fun t _ => f t,h⟩

theorem no_static_from_runs :
    ¬ ∃ read : Plan Target One → (Env One → Bool) → List Bool,
      ∀ p : Plan Source One, read p.emit p.ran = p.positions := by
  let p (b : Bool) : Plan Source One :=
    .branch (.prim .succ (.var .here)) (.leaf (tagged false (.var .here)))
      (.leaf (tagged b (.var .here)))
  rintro ⟨f,h⟩
  have eq : (p true).ran = (p false).ran := by
    funext ρ
    rw [← prune_run,← prune_run (p false)]
    rfl
  have a := h (p true)
  have erase : (p true).emit = (p false).emit := by
    simp only [p,emit,map,payload,recording,erase_tagged]
  rw [eq,erase] at a
  have b := h (p false)
  exact (by decide : [false,true] ≠ [false,false]) (a.symm.trans b)

theorem no_position :
    ¬ ∃ read : Target One → Bool → List Bool,
      ∀ p : Plan Source One, ∀ ρ, read (payload (p.select ρ)).1 (p.ran ρ) = p.route ρ := by
  rintro ⟨read,h⟩
  have a := h (pair true true) ((),1)
  have b := h (pair true true) ((),0)
  exact (by decide : [true] ≠ [false]) (a.symm.trans b)

end SquareKit.FinalPacket.Origin.Plan
