import Examples.PacketRecord

/-! Attach a packet program to each exit of a scoped decision tree.
Selecting an exit keeps the binders in scope. Branches test nonzero indices. -/
namespace SquareKit.FinalPacket.Origin
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index Target)

inductive Plan (A : Ctx → Type u) : Ctx → Type u
  | leaf {Γ} (a : A Γ) : Plan A Γ
  | bind {Γ} (x : Index Γ) (body : Plan A (.base :: Γ)) : Plan A Γ
  | branch {Γ} (test : Index Γ) (yes no : Plan A Γ) : Plan A Γ

namespace Plan
variable {A : Ctx → Type u} {B : Ctx → Type v} {Γ Δ Θ : Ctx}

def map (f : ∀ {G}, A G → B G) : {G : Ctx} → Plan A G → Plan B G
  | _, .leaf a => .leaf (f a)
  | _, .bind x p => .bind x (map f p)
  | _, .branch x p q => .branch x (map f p) (map f q)

def subst (f : ∀ {G H}, Term.Sub Op G H → A G → A H) :
    {G H : Ctx} → Term.Sub Op G H → Plan A G → Plan A H
  | _, _, s, .leaf a => .leaf (f s a)
  | _, _, s, .bind x p => .bind (Term.subst s x) (subst f (Term.liftSub s) p)
  | _, _, s, .branch x p q => .branch (Term.subst s x) (subst f s p) (subst f s q)

def adjust (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) : Plan Source Δ :=
  p.subst (fun s a => a.subst s) s

theorem adjust_comp (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) (u : Term.Sub Op Δ Θ) :
    (p.adjust s).adjust u = p.adjust (Term.Sub.comp s u) := by
  unfold adjust
  induction p generalizing Δ Θ with
  | leaf a => simp only [subst,Source.subst_comp]
  | bind _ _ ih => simp only [subst,Term.subst_comp,Term.liftSub_comp,ih]
  | branch _ _ _ ih jh => simp only [subst,Term.subst_comp,ih,jh]

def active (x : Index Γ) (ρ : Env Γ) : Bool := decide (eval denote x ρ ≠ 0)

def pick (roll : ∀ {G}, Index G → A (.base :: G) → A G) :
    {G : Ctx} → Plan A G → Env G → A G
  | _, .leaf a, _ => a
  | _, .bind x p, ρ => roll x (pick roll p (ρ,eval denote x ρ))
  | _, .branch x p q, ρ => if active x ρ then pick roll p ρ else pick roll q ρ

/-- Specialize this plan at an environment. Retain all selected bindings
as syntax, including a binder that never influences a test. -/
def select (p : Plan Source Γ) := p.pick Source.bind

theorem pick_map (p : Plan A Γ) (f : ∀ {G}, A G → B G)
    (r : ∀ {G}, Index G → A (.base :: G) → A G)
    (t : ∀ {G}, Index G → B (.base :: G) → B G)
    (h : ∀ {G} (x : Index G) a, f (r x a) = t x (f a)) (ρ : Env Γ) :
    (p.map f).pick t ρ = f (p.pick r ρ) := by
  induction p with
  | leaf => rfl
  | bind _ _ ih => simp only [map,pick,h,ih]
  | branch _ _ _ ih jh => simp only [map,pick,ih,jh]; split <;> rfl

theorem select_adjust (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) (ρ : Env Δ) :
    (p.adjust s).select ρ = (p.select (Term.Sub.pull denote s ρ)).subst s := by
  unfold select adjust
  induction p generalizing Δ with
  | leaf => rfl
  | bind _ _ ih =>
    simp only [subst,pick,ih,Term.Sub.eval_substitution,Source.bind_subst]
    rw [Term.Sub.pull_lift denote s ρ (a := .base)]
  | branch _ _ _ ih jh =>
    simp only [subst,pick,active,Term.Sub.eval_substitution,ih,jh]
    exact (apply_ite (fun (a : Source _) => a.subst s) _ _ _).symm

def emit (p : Plan Source Γ) : Plan Target Γ := p.map (fun a => (payload a).1)

theorem emit_adjust (p : Plan Source Γ) (s : Term.Sub Op Γ Δ) :
    (p.adjust s).emit = p.emit.subst Term.subst s := by
  unfold adjust emit
  induction p generalizing Δ with
  | leaf => simp only [subst,map,payload_subst]
  | bind _ _ ih => simp only [subst,map,ih]
  | branch _ _ _ ih jh => simp only [subst,map,ih,jh]

theorem emit_select (p : Plan Source Γ) (ρ : Env Γ) :
    p.emit.pick (fun x t => .letE x t) ρ = (payload (p.select ρ)).1 := by
  refine pick_map p (fun a => (payload a).1) Source.bind (fun x t => .letE x t) ?_ ρ
  intro G x a
  simp only [payload,recording]
  rfl
end Plan
end SquareKit.FinalPacket.Origin
