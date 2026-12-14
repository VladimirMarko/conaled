import Examples.FinalPacket

namespace SquareKit.FinalPacket.Late
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet selected)
open OpenPacket (Env Index)
variable {Γ Δ : Ctx}

/-- Dynamic values of packet-level binders, outermost first, with the final selection. -/
def journal : Algebra where
  Carrier Γ := Env Γ → List Nat × Packet
  host x ρ := ([], selected (eval denote x ρ))
  extra x ρ := ([], OpenPacket.Variant.lastChoice (eval denote x ρ))
  bind x b ρ :=
    let n := eval denote x ρ
    let r := b (ρ, n)
    (n :: r.1, r.2)

theorem distinct (x : Index Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (((Code.retained x).subst s).run journal ρ).1 ≠
      (((Code.inlined x).subst s).run journal ρ).1 := by
  intro h
  cases h

def forget : Hom journal evaluate where
  map p ρ := (p ρ).2
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem execute (p : Code Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) (p.run quotation)).code tail)
      (ρ, z) = (fields (p.run journal ρ).2, z) := by
  rw [p.execute, ← p.uniform forget]
  rfl

def pull : Hom journal (shifted journal) where
  map {_} p {_} s ρ := p (Term.Sub.pull denote s ρ)
  host x := by
    funext Δ s ρ
    exact congrArg (fun n => ([], selected n)) (Term.Sub.eval_substitution denote s x ρ).symm
  extra x := by
    funext Δ s ρ
    exact congrArg (fun n => ([], OpenPacket.Variant.lastChoice n))
      (Term.Sub.eval_substitution denote s x ρ).symm
  bind x b := by
    funext Δ s ρ
    dsimp [shifted, journal]
    rw [Term.Sub.pull_lift, Term.Sub.eval_substitution]

theorem subst (p : Code Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (p.subst s).run journal ρ = p.run journal (Term.Sub.pull denote s ρ) :=
  congrArg (fun f : (shifted journal).Carrier Γ => f s ρ) (p.uniform pull).symm

abbrev One : Ctx := [.base]
abbrev Three : Ctx := [.base, .base, .base]

/-- let a = x+1 in let b = 2*a in select i -/
def nested (choose : Index Three → Code Three) (i : Index Three) : Code One :=
  .bind (.prim .succ (.var .here)) (.bind (.prim .twice (.var .here)) (choose i))

def free : Index Three := .var (.there (.there .here))
def outer : Index Three := .var (.there .here)
def inner : Index Three := .var .here

def read (p : Code One) (n : Nat) :=
  let r := p.run journal ((), n)
  (r.1, fields r.2)

open OpenPacket.Binder (doubleInput)
open OpenPacket.Variant (bump)

/-- Substitute x := y+1, then y := 2*z. At z = 3 the slots x,a,b hold 7,8,16. -/
def staged (p : Code One) := (p.subst bump).subst doubleInput

theorem captures :
    read (staged (nested .host free)) 3 = ([8,16], (8,8)) ∧
    read (staged (nested .extra free)) 3 = ([8,16], (8,9)) ∧
    read (staged (nested .extra outer)) 3 = ([8,16], (9,10)) ∧
    read (staged (nested .extra inner)) 3 = ([8,16], (17,18)) := by
  simp only [read, staged, subst]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reversed :
    read (((nested .extra free).subst doubleInput).subst bump) 3 = ([9,18], (9,10)) := rfl

theorem quoted :
    (staged (nested .extra free)).run quotation =
      .letE (.prim .succ (.prim .succ (.prim .twice (.var .here))))
        (.letE (.prim .twice (.var .here))
          (.letE (.prim .succ (.prim .succ (.prim .twice free)))
            (.pair (.var .here) (.prim .succ (.var .here))))) := by
  unfold staged
  rw [Code.subst_quotation, Code.subst_quotation]
  rfl

theorem executed {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote)
      ((staged (nested .extra free)).run quotation)).code tail) (((), 3), z) =
        ((8,9), z) := by
  rw [execute]
  exact congrArg (fun r => (r.2, z)) captures.2.1

/-- Even access to the entire packet function cannot reconstruct these entries. -/
theorem no_decoder (x : Index Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    ¬ ∃ d : (Env Δ → Packet) → List Nat, ∀ p : Code Γ,
        d ((p.subst s).run evaluate) = ((p.subst s).run journal ρ).1 := by
  rintro ⟨d, hd⟩
  apply distinct x s ρ
  rw [← hd, ← hd]
  apply congrArg d
  funext η
  rw [Code.subst_evaluate, Code.subst_evaluate, Code.same_packet]

end SquareKit.FinalPacket.Late
