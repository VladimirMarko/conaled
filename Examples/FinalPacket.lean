import Examples.PacketBinder
import Examples.PacketVariant

/-! A final encoding for the packet layer. Index expressions retain
their existing typed syntax and can contain arbitrary first-order terms. -/
namespace SquareKit.FinalPacket
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet selected)
open OpenPacket (Env Index Program)

structure Algebra where
  Carrier : Ctx → Type
  host : ∀ {Γ}, Index Γ → Carrier Γ
  extra : ∀ {Γ}, Index Γ → Carrier Γ
  bind : ∀ {Γ}, Index Γ → Carrier (.base :: Γ) → Carrier Γ

structure Hom (A B : Algebra) where
  map : ∀ {Γ}, A.Carrier Γ → B.Carrier Γ
  host : ∀ {Γ} (x : Index Γ), map (A.host x) = B.host x
  extra : ∀ {Γ} (x : Index Γ), map (A.extra x) = B.extra x
  bind : ∀ {Γ} (x : Index Γ) b, map (A.bind x b) = B.bind x (map b)

abbrev Raw (Γ : Ctx) := (A : Algebra) → A.Carrier Γ

variable {Γ Δ : Ctx}

def Uniform (p : Raw Γ) : Prop :=
  ∀ {A B : Algebra} (h : Hom A B), h.map (p A) = p B

structure Code (Γ : Ctx) where
  run : Raw Γ
  uniform : Uniform run

namespace Code

def host (x : Index Γ) : Code Γ :=
  ⟨fun A => A.host x, fun h => h.host x⟩

def extra (x : Index Γ) : Code Γ :=
  ⟨fun A => A.extra x, fun h => h.extra x⟩

def bind (x : Index Γ) (b : Code (.base :: Γ)) : Code Γ where
  run A := A.bind x (b.run A)
  uniform h := (h.bind x _).trans (congrArg _ (b.uniform h))

end Code

/-- Delay interpretation until a substitution is supplied. -/
def shifted (A : Algebra) : Algebra where
  Carrier Γ := ∀ {Δ}, Term.Sub Op Γ Δ → A.Carrier Δ
  host {_} x {_} s := A.host (Term.subst s x)
  extra {_} x {_} s := A.extra (Term.subst s x)
  bind {_} x b {_} s := A.bind (Term.subst s x) (b (Term.liftSub s))

def Hom.shiftedMap {A B : Algebra} (h : Hom A B) : Hom (shifted A) (shifted B) where
  map {Γ} p {Δ} s := h.map (p s)
  host x := by funext Δ s; exact h.host (Term.subst s x)
  extra x := by funext Δ s; exact h.extra (Term.subst s x)
  bind x b := by funext Δ s; exact h.bind (Term.subst s x) (b (Term.liftSub s))

def Code.subst (p : Code Γ) (s : Term.Sub Op Γ Δ) : Code Δ where
  run A := p.run (shifted A) s
  uniform {_ B} h := congrArg (fun f : (shifted B).Carrier Γ => f s) (p.uniform h.shiftedMap)

theorem Code.bind_subst (s : Term.Sub Op Γ Δ) (x : Index Γ) (p : Code (.base :: Γ)) :
    (bind x p).subst s = bind (Term.subst s x) (p.subst (Term.liftSub s)) := rfl

def evaluate : Algebra where
  Carrier Γ := Env Γ → Packet
  host x ρ := selected (eval denote x ρ)
  extra x ρ := OpenPacket.Variant.lastChoice (eval denote x ρ)
  bind x b ρ := b (ρ, eval denote x ρ)

def quotation : Algebra where
  Carrier := OpenPacket.Target
  host x := .letE (.prim .succ x) (.pair (.var .here) (.var .here))
  extra x := .letE (.prim .succ x) (.pair (.var .here) (.prim .succ (.var .here)))
  bind x b := .letE x b

def certified : Algebra where
  Carrier := Program
  host := OpenPacket.standard
  extra := OpenPacket.Variant.lastPacket
  bind := OpenPacket.Binder.letIndex

def meaning : Hom certified evaluate where
  map p := p.meaning
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

def target : Hom certified quotation where
  map p := p.target
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

def reindex : Hom certified (shifted certified) where
  map {Γ} p {Δ} s := p.reindex s
  host x := by funext Δ s; exact OpenPacket.standard_reindex s x
  extra x := by funext Δ s; exact OpenPacket.Variant.lastPacket_reindex s x
  bind x b := by funext Δ s; exact OpenPacket.Binder.letIndex_reindex s x b

namespace Code

theorem correct (p : Code Γ) (ρ : Env Γ) :
    eval denote (p.run quotation) ρ = fields (p.run evaluate ρ) := by
  rw [← p.uniform target, ← p.uniform meaning]
  exact (p.run certified).correct ρ

theorem execute (p : Code Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) (p.run quotation)).code tail)
      (ρ, z) = (fields (p.run evaluate ρ), z) := by
  rw [← p.uniform target, ← p.uniform meaning]
  exact (p.run certified).execute ρ z

theorem subst_certified (p : Code Γ) (s : Term.Sub Op Γ Δ) :
    (p.subst s).run certified = (p.run certified).reindex s :=
  congrArg (fun f : (shifted certified).Carrier Γ => f s) (p.uniform reindex).symm

theorem subst_quotation (p : Code Γ) (s : Term.Sub Op Γ Δ) :
    (p.subst s).run quotation = Term.subst s (p.run quotation) := by
  rw [← (p.subst s).uniform target, ← p.uniform target, p.subst_certified]
  rfl

theorem subst_evaluate (p : Code Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (p.subst s).run evaluate ρ = p.run evaluate (Term.Sub.pull denote s ρ) := by
  rw [← (p.subst s).uniform meaning, ← p.uniform meaning, p.subst_certified]
  rfl

def retained (x : Index Γ) : Code Γ := bind x (extra (.var .here))

def inlined (x : Index Γ) : Code Γ :=
  (extra (Γ := .base :: Γ) (.var .here)).subst (Term.Sub.pair Term.Sub.ident x)

theorem same_packet (x : Index Γ) :
    (retained x).run evaluate = (inlined x).run evaluate := rfl

end Code

end SquareKit.FinalPacket
