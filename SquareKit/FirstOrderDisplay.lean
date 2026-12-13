import SquareKit.FirstOrderContext

/-! A finite dependent fragment over an unrestricted first-order input.
A bound is executable syntax in the earlier context. The compiler continues
to see the same simple types. Admission restricts the legal environments. -/
namespace FirstOrderCompiler
open Term (Sub subst)
variable {P : Ty → Ty → Type} {Γ Δ Θ : Ctx}

inductive Display (P : Ty → Ty → Type) : Ctx → Type where
  | input : Display P [.base]
  | extend {Γ : Ctx} (D : Display P Γ) (bound : Term P Γ .base) : Display P (.base :: Γ)

namespace Display
variable (m : {a b : Ty} → P a b → Val Nat a → Val Nat b)

def Valid : {G : Ctx} → Display P G → Val Nat (context G) → Prop
  | _, .input, _ => True
  | _, .extend D A, (ρ, x) => Valid D ρ ∧ x < eval m A ρ

abbrev Point (D : Display P Γ) := {ρ : Val Nat (context Γ) // Valid m D ρ}

structure Map (D : Display P Δ) (G : Display P Γ) where
  raw : Sub P Γ Δ
  valid : ∀ x : Point m D, Valid m G (Sub.pull m raw x.val)

structure Section (G : Display P Γ) (A : Term P Γ .base) where
  body : Term P Γ .base
  valid : ∀ x : Point m G, eval m body x.val < eval m A x.val

variable {m} {G : Display P Γ} {D : Display P Δ} {T : Display P Θ}
    {A : Term P Γ .base}

def Section.read (u : Section m G A) (x : Point m G) : Fin (eval m A x.val) :=
  ⟨_, u.valid x⟩

/-- Keep both the fiber and the chosen element when comparing observations. -/
def Section.observe (u : Section m G A) (x : Point m G) : (n : Nat) × Fin n :=
  ⟨_, u.read x⟩

namespace Map

theorem ext {s t : Map m D G} (h : @Eq (Sub P Γ Δ) s.raw t.raw) : s = t := by
  cases s
  cases t
  congr

def act (s : Map m D G) (x : Point m D) : Point m G := ⟨_, s.valid x⟩

def ident (G : Display P Γ) : Map m G G where
  raw := Sub.ident
  valid x := by rw [Sub.pull_ident]; exact x.property

def comp (s : Map m D G) (t : Map m T D) : Map m T G where
  raw := Sub.comp s.raw t.raw
  valid x := by rw [Sub.pull_comp]; exact s.valid (t.act x)

theorem act_ident (x : Point m G) : (ident G).act x = x :=
  Subtype.ext (Sub.pull_ident m x.val)

theorem act_comp (s : Map m D G) (t : Map m T D) (x : Point m T) :
    (s.comp t).act x = s.act (t.act x) := Subtype.ext (Sub.pull_comp m s.raw t.raw x.val)

theorem ident_comp (s : Map m D G) : (ident G).comp s = s := ext (Sub.ident_comp s.raw)

theorem comp_ident (s : Map m D G) : s.comp (ident D) = s := ext (Sub.comp_ident s.raw)

theorem assoc {Ξ : Ctx} {X : Display P Ξ} (s : Map m D G) (t : Map m T D) (u : Map m X T) :
    (s.comp t).comp u = s.comp (t.comp u) := ext (Sub.assoc s.raw t.raw u.raw)

/-- A well-scoped renaming still has to preserve dependent admission. -/
def ofRenaming (r : Term.Ren Γ Δ)
    (valid : ∀ x : Point m D, Valid m G (Sub.pull m (fun v => .var (r v)) x.val)) :
    Map m D G := ⟨fun v => .var (r v), valid⟩

def drop (G : Display P Γ) (A : Term P Γ .base) : Map m (.extend G A) G :=
  ofRenaming (fun v => .there v) (fun x => by
    rcases x with ⟨⟨ρ, x⟩, h⟩
    change Valid m G (Sub.pull m Sub.drop (ρ, x))
    rw [Sub.pull_drop]
    exact h.1)

theorem drop_rename (G : Display P Γ) (A : Term P Γ .base) {a : Ty} (u : Term P Γ a) :
    subst (drop (m := m) G A).raw u = Term.rename (fun v => .there v) u :=
  Term.subst_rename_vars _ _

end Map

def Section.reindex (u : Section m G A) (s : Map m D G) :
    Section m D (subst s.raw A) where
  body := subst s.raw u.body
  valid x := by
    rw [Sub.eval_substitution, Sub.eval_substitution]
    exact u.valid (s.act x)

theorem Section.observe_reindex (u : Section m G A) (s : Map m D G) (x : Point m D) :
    (u.reindex s).observe x = u.observe (s.act x) := by
  suffices h : ∀ {a b : Nat} {i : Fin a} {j : Fin b}, a = b → i.val = j.val →
      (⟨a, i⟩ : (n : Nat) × Fin n) = ⟨b, j⟩ from
    h (Sub.eval_substitution m s.raw A x.val) (Sub.eval_substitution m s.raw u.body x.val)
  intro a b i j hab hij
  subst b
  rw [Fin.ext hij]

def Section.convert {A' : Term P Γ .base} (u : Section m G A) (h : A = A') : Section m G A' where
  body := u.body
  valid x := by rw [← h]; exact u.valid x

def generic (G : Display P Γ) (A : Term P Γ .base) :
    Section m (.extend G A) (subst (Map.drop (m := m) G A).raw A) where
  body := .var .here
  valid x := by
    rcases x with ⟨⟨ρ, x⟩, h⟩
    change x < eval m (subst Sub.drop A) (ρ, x)
    rw [Sub.eval_substitution, Sub.pull_drop]
    exact h.2

namespace Map

def pair (s : Map m D G) (u : Section m D (subst s.raw A)) : Map m D (.extend G A) where
  raw := Sub.pair s.raw u.body
  valid x := by
    rw [Sub.pull_pair]
    refine ⟨s.valid x, ?_⟩
    have h := u.valid x
    rw [Sub.eval_substitution] at h
    exact h

def last (s : Map m D (.extend G A)) : Section m D (subst ((drop G A).comp s).raw A) where
  body := s.raw .here
  valid x := by
    rw [Sub.eval_substitution]
    exact (s.valid x).2

theorem drop_pair (s : Map m D G) (u : Section m D (subst s.raw A)) :
    (drop G A).comp (pair s u) = s := ext (Sub.drop_pair s.raw u.body)

theorem last_pair (s : Map m D G) (u : Section m D (subst s.raw A)) :
    (pair s u).last = u := rfl

theorem pair_unique (s : Map m D (.extend G A)) :
    pair ((drop G A).comp s) s.last = s := ext (Sub.pair_unique s.raw)

/-- Lift explicit syntax under a dependent binder. -/
def lift (s : Map m D G) (A : Term P Γ .base) :
    Map m (.extend D (subst s.raw A)) (.extend G A) where
  raw := Term.liftSub s.raw
  valid x := by
    rcases x with ⟨⟨ρ, x⟩, h⟩
    rw [Sub.pull_lift]
    refine ⟨s.valid ⟨ρ, h.1⟩, ?_⟩
    have hx : x < eval m (subst s.raw A) ρ := h.2
    rw [Sub.eval_substitution] at hx
    exact hx

/-- Reindex the generic variable's bound for the combinator construction. -/
def fresh (s : Map m D G) (A : Term P Γ .base) :
    Section m (.extend D (subst s.raw A))
      (subst (s.comp (drop D (subst s.raw A))).raw A) := by
  exact (generic D (subst s.raw A)).convert (Term.subst_comp s.raw Sub.drop A)

theorem lift_pair (s : Map m D G) (A : Term P Γ .base) :
    s.lift A = pair (s.comp (drop D (subst s.raw A))) (s.fresh A) := by
  exact ext (Sub.lift_pair s.raw)

theorem drop_lift (s : Map m D G) (A : Term P Γ .base) :
    (drop G A).comp (s.lift A) = s.comp (drop D (subst s.raw A)) := by
  rw [lift_pair, drop_pair]

end Map

theorem Section.observe_comp (u : Section m G A) (s : Map m D G) (t : Map m T D) (x : Point m T) :
    ((u.reindex s).reindex t).observe x = (u.reindex (s.comp t)).observe x := by
  rw [observe_reindex, observe_reindex, observe_reindex, Map.act_comp]

theorem Section.observe_ident (u : Section m G A) (x : Point m G) :
    (u.reindex (Map.ident G)).observe x = u.observe x := by
  rw [observe_reindex, Map.act_ident]

/-- Substituting under an unused binder cannot capture the selected term. -/
theorem Section.observe_weaken (u : Section m G A) (s : Map m D G) (C : Term P Γ .base)
    (x : Point m (.extend D (subst s.raw C))) :
    ((u.reindex (Map.drop G C)).reindex (s.lift C)).observe x =
      (u.reindex s).observe ((Map.drop D (subst s.raw C)).act x) := by
  rw [observe_comp, Map.drop_lift, ← observe_comp, observe_reindex]

end Display
end FirstOrderCompiler
