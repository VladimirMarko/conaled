import Examples.ContextualExchange
import Examples.PacketRecord
import Examples.PacketRequested
import Examples.FinalPacketControls

/-! Failure witnesses for a reviewer, a cached result and erased provenance. -/
namespace SquareKit.FinalPacket.Origin
open FirstOrderCompiler LanguagePacket
open OpenPacket (Index Env Program)
open Late (One Three free outer inner)
open OpenPacket.Binder (doubleInput)
open OpenPacket.Variant (bump)

variable {Γ Δ : Ctx}

def broken : Extended where
  Carrier _ := Bool
  host _ := false
  extra _ := false
  request _ := true
  bind _ _ := false

def fixedResult : Hom broken.toAlgebra (delay broken).toAlgebra where
  map {_} b {_} _ := b
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem broken_stable (p : Source Γ) (s : Term.Sub Op Γ Δ) :
    (p.subst s).run broken = p.run broken := by
  rw [p.run_subst]
  have h := (preserves_iff (A := broken) (B := delay broken) fixedResult).mp (fun _ => rfl) p
  exact congrArg (fun f : (delay broken).Carrier Γ => f s) h.symm

def nested (choose : Index Three → Source Three) (i : Index Three) : Source One :=
  .bind (.prim .succ (.var .here)) (.bind (.prim .twice (.var .here)) (choose i))

def staged (p : Source One) := (p.subst bump).subst doubleInput

def observe (p : Source One) :=
  let r := p.run (recorded Late.journal)
  ((r.1 ((),3)).1,fields (r.1 ((),3)).2,r.2)

def implicitChoice (x : Index Γ) := Source.old (.extra x)

theorem readings (i : Index Three) :
    let p := staged (nested .request i)
    let q := staged (nested implicitChoice i)
    payload p = ((payload q).1,true) ∧
    observe p = ((Late.read (Late.staged (Late.nested .extra i)) 3).1,
      (Late.read (Late.staged (Late.nested .extra i)) 3).2,true) ∧
    observe q = ((Late.read (Late.staged (Late.nested .extra i)) 3).1,
      (Late.read (Late.staged (Late.nested .extra i)) 3).2,false) := by
  simp only [payload,observe,recording]
  exact ⟨rfl,rfl,rfl⟩

example : observe (staged (nested .request free)) = ([8,16],(8,9),true) ∧
    observe (staged (nested .request outer)) = ([8,16],(9,10),true) ∧
    observe (staged (nested .request inner)) = ([8,16],(17,18),true) ∧
    observe (staged (nested (fun x => .old (.host x)) free)) = ([8,16],(8,8),false) ∧
    observe (((nested .request free).subst doubleInput).subst bump) = ([9,18],(9,10),true) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : (Source.request free).run broken = true ∧
    (staged (nested .request free)).run broken = false ∧
    (staged (nested .request free)).run reviewer = true := ⟨rfl,rfl,rfl⟩

/-- A local certificate needs no new execution or reindexing proof. -/
theorem local_request (x : Index Γ) (s : Term.Sub Op Γ Δ) :
    ((Source.request x).run (mirror certified)).reindex s =
      (Source.request (Term.subst s x)).run (mirror certified) :=
  OpenPacket.Variant.lastPacket_reindex s x

/-- A known request can be interpreted without assigning either old selector. -/
def count : Only where
  Carrier _ := Nat
  request _ := 0
  bind _ n := n+1

example : runOnly (staged (nested .request free)) rfl count = (2 : Nat) := rfl

def altered : Extended := ⟨certified,OpenPacket.Variant.inlineNonvar⟩

theorem altered_meaning (p : Source Γ) :
    (p.run altered).meaning = p.erase.run evaluate :=
  ((preserves_iff (A := altered) (B := mirror evaluate) meaning).mp
    OpenPacket.Variant.inline_meaning p).trans (p.run_mirror evaluate)

example :
    let p := Source.request (.var .here : Index One)
    Term.subst bump (p.run altered).target ≠ ((p.subst bump).run altered).target :=
  selective_fails

theorem flip (x : Index Γ) :
    let p := Source.request x
    let q := Source.old (.extra x)
    p.run (mirror certified) = q.run (mirror certified) ∧
    ((payload p).1,false) = payload q ∧ payload p ≠ payload q := by
  refine ⟨rfl,rfl,fun h => ?_⟩
  exact Bool.false_ne_true (congrArg Source.requested (payload_injective h.symm))

theorem old_control (x : Index Γ) (s : Term.Sub Op Γ Δ) :
    let p := (Source.old (Code.retained x)).subst s
    let q := (Source.old (Code.inlined x)).subst s
    p.run (mirror evaluate) = q.run (mirror evaluate) ∧ p.requested = q.requested ∧
    (payload p).1 ≠ (payload q).1 := by
  refine ⟨rfl,rfl,fun e => ?_⟩
  obtain ⟨a,b,_⟩ := separation s x
  have h := congrArg spine e
  exact (by decide : (2 : Nat) ≠ 1) (a.symm.trans (h.trans b))

open ContextualPacket

def swapped (b : Bool) : Source (scope 2) :=
  ⟨encode ((Exchange.nested .last).subst Exchange.swap).lower,b,fun _ => rfl⟩

def shortened (b : Bool) : Source (scope 2) :=
  ⟨encode Exchange.shortened.lower,b,fun _ => rfl⟩

def compiled (p : Source (scope 2)) (y z : Nat) :=
  (StackMachine.run denote ((compile (StackMachine.target Op denote) (payload p).1).code [])
    ((((),y),z),())).1

/-- Deleting the unused inner binder also passes a check of the source mark. -/
theorem unused_binder (b : Bool) (y z : Nat) :
    (payload (swapped b)).2 = b ∧ (payload (shortened b)).2 = b ∧
    compiled (swapped b) y z = (y+2,y+3) ∧
    compiled (shortened b) y z = compiled (swapped b) y z ∧
    (payload (swapped b)).1 ≠ (payload (shortened b)).1 := by
  obtain ⟨_,result,_,same⟩ := Exchange.changed y z
  simp only [compiled,payload,recording,swapped,shortened]
  refine ⟨True.intro,True.intro,result,same,?_⟩
  have h := Exchange.target_rejects.2.2
  rw [← Exchange.swapped] at h
  exact h

end SquareKit.FinalPacket.Origin
