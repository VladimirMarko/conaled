import Examples.FinalPacketComparison

/-! Distinguish a requested selection from an automatic one in a one-leaf grammar. -/
namespace SquareKit.FinalPacket.Origin
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index Target)

variable {Γ Δ Θ : Ctx}

def endsExtra : Algebra where
  Carrier _ := Bool
  host _ := false
  extra _ := true
  bind _ b := b

def keepEnd : Hom endsExtra (shifted endsExtra) where
  map {_} b {_} _ := b
  host _ := rfl
  extra _ := rfl
  bind _ _ := rfl

theorem subst_endsExtra (p : Code Γ) (s : Term.Sub Op Γ Δ) :
    (p.subst s).run endsExtra = p.run endsExtra :=
  congrArg (fun f : (shifted endsExtra).Carrier Γ => f s) (p.uniform keepEnd).symm

/-- A mark can only accompany an extra selection. A binder passes through
the mark of its unique packet body. -/
structure Source (Γ : Ctx) where
  erase : Code Γ
  requested : Bool
  legal : requested = true → erase.run endsExtra = true

abbrev Handler (A : Algebra) := ∀ {Γ}, Index Γ → A.Carrier Γ

structure Extended extends Algebra where
  request : Handler toAlgebra

def mirror (A : Algebra) : Extended := ⟨A, A.extra⟩

namespace Source

def old (p : Code Γ) : Source Γ := ⟨p,false,by simp⟩

def request (x : Index Γ) : Source Γ := ⟨.extra x,true,fun _ => rfl⟩

def bind (x : Index Γ) (p : Source (.base :: Γ)) : Source Γ :=
  ⟨.bind x p.erase,p.requested,p.legal⟩

def subst (p : Source Γ) (s : Term.Sub Op Γ Δ) : Source Δ :=
  ⟨p.erase.subst s,p.requested,fun h => (subst_endsExtra p.erase s).trans (p.legal h)⟩

theorem ext {p q : Source Γ} (e : p.erase = q.erase) (b : p.requested = q.requested) :
    p = q := by
  cases p
  cases q
  congr

theorem subst_comp (p : Source Γ) (s : Term.Sub Op Γ Δ) (u : Term.Sub Op Δ Θ) :
    (p.subst s).subst u = p.subst (Term.Sub.comp s u) :=
  ext (p.erase.subst_comp s u) rfl

theorem bind_subst (s : Term.Sub Op Γ Δ) (x : Index Γ) (p : Source (.base :: Γ)) :
    (bind x p).subst s = bind (Term.subst s x) (p.subst (Term.liftSub s)) := rfl

def run (p : Source Γ) (E : Extended) : E.Carrier Γ :=
  if p.requested then p.erase.run { E.toAlgebra with extra := E.request }
  else p.erase.run E.toAlgebra

theorem run_old (p : Code Γ) (E : Extended) : (old p).run E = p.run E.toAlgebra := rfl

theorem run_request (x : Index Γ) (E : Extended) : (request x).run E = E.request x := rfl

theorem run_bind (p : Source (.base :: Γ)) (x : Index Γ) (E : Extended) :
    (bind x p).run E = E.bind x (p.run E) := by
  by_cases h : p.requested = true <;> simp [run,bind,h] <;> rfl

theorem run_mirror (p : Source Γ) (A : Algebra) : p.run (mirror A) = p.erase.run A := by
  unfold run
  split <;> rfl

end Source

variable {A B : Extended}

def Preserves (h : Hom A.toAlgebra B.toAlgebra) : Prop :=
  ∀ {Γ} (x : Index Γ), h.map (A.request x) = B.request x

/-- An old map already respects three clauses. The fourth equation is
necessary and sufficient, even when clients nest arbitrary binders. -/
theorem preserves_iff (h : Hom A.toAlgebra B.toAlgebra) :
    Preserves h ↔ ∀ {Γ} (p : Source Γ), h.map (p.run A) = p.run B := by
  constructor
  · intro law Γ p
    unfold Source.run
    split
    · let f : Hom { A.toAlgebra with extra := A.request } { B.toAlgebra with extra := B.request } :=
        ⟨h.map,h.host,law,h.bind⟩
      exact p.erase.uniform f
    · exact p.erase.uniform h
  · exact fun keep {_} x => keep (.request x)

def delay (E : Extended) : Extended where
  toAlgebra := shifted E.toAlgebra
  request {_} x {_} s := E.request (Term.subst s x)

theorem Source.run_subst (p : Source Γ) (s : Term.Sub Op Γ Δ) (E : Extended) :
    (p.subst s).run E = p.run (delay E) s := by
  by_cases h : p.requested = true <;> simp [run,subst,h] <;> rfl

/-- The caller only supplies a handler if this program uses the extension. -/
def localRun (p : Source Γ) (A : Algebra) (need : p.requested = true → Handler A) :
    A.Carrier Γ :=
  if h : p.requested then p.erase.run { A with extra := need h } else p.erase.run A

theorem localRun_eq (p : Source Γ) (E : Extended) :
    localRun p E.toAlgebra (fun _ => E.request) = p.run E := by
  unfold localRun Source.run
  split <;> simp_all

theorem old_run (p : Code Γ) (A : Algebra) :
    localRun (.old p) A (fun h => Bool.false_ne_true h |>.elim) = p.run A := rfl

open PacketInteraction

theorem Source.induction {P : ∀ {Γ}, Source Γ → Prop}
    (oldCase : ∀ {Γ} (p : Code Γ), P (.old p))
    (requestCase : ∀ {Γ} (x : Index Γ), P (.request x))
    (bindCase : ∀ {Γ} (x : Index Γ) (p : Source (.base :: Γ)), P p → P (.bind x p))
    (p : Source Γ) : P p := by
  obtain ⟨c,b,h⟩ := p
  cases b with
  | false => exact oldCase c
  | true =>
    revert h
    rw [← encode_decode c]
    generalize c.tree = t
    clear c
    induction t with
    | host x => intro h; cases h rfl
    | extra x => intro h; exact requestCase x
    | bind x b ih =>
      intro h
      exact bindCase x ⟨encode b,true,h⟩ (ih h)

end SquareKit.FinalPacket.Origin
