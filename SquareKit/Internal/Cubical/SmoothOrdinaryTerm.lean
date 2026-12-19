import SquareKit.Internal.Cubical.SmoothCodeTerm

/-! Ordinary paths and Code have a common pair of endpoints. Each sort
can occur inside the other in the image of a simultaneous substitution. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
universe v
inductive Kind where
  | code
  | path

variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Kind → Type v} {s : Kind}

abbrev Declarations (Γ : Context α V) (I : Kind → Type v) := ∀ s, I s → Boundary Γ

inductive Term (Γ : Context α V) (I : Kind → Type v) : Kind → Type v where
  | var {s : Kind} (i : I s) : Term Γ I s
  | refl (s : Kind) {a : Ty α} {x : Raw α V .ordinary} (t : HasType Γ x a.flat) : Term Γ I s
  | encode : Term Γ I .path → Term Γ I .code
  | decode : Term Γ I .code → Term Γ I .path

def Term.boundary (P : Declarations Γ I) {s : Kind} : Term Γ I s → Boundary Γ
  | .var i => P _ i
  | .refl _ t => .ofTerms t t
  | .encode t => t.boundary P
  | .decode t => t.boundary P

structure Assignment (P : Declarations Γ I) (Q : Declarations Δ J) (h : σ.Typed Γ Δ) where
  value : ∀ s, I s → Term Δ J s
  typed : ∀ s i, Boundary.Same ((value s i).boundary Q) ((P s i).subst h)

variable {P : Declarations Γ I} {Q : Declarations Δ J} {S : Declarations Θ L}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)

def Term.subst (f : Assignment P Q h) {s : Kind} : Term Γ I s → Term Δ J s
  | .var i => f.value _ i
  | .refl k t => .refl k (t.subst h)
  | .encode t => .encode (t.subst f)
  | .decode t => .decode (t.subst f)

theorem Term.typed (t : Term Γ I s) :
    Boundary.Same ((t.subst f).boundary Q) ((t.boundary P).subst h) := by
  induction t with
  | var i => exact f.typed _ i
  | refl => exact .refl _
  | encode _ ih | decode _ ih => exact ih

def Assignment.paste : Assignment P S (h.paste g) where
  value s i := (f.value s i).subst k
  typed s i := by
    rw [← Boundary.paste]
    exact (Term.typed k _).trans ((f.typed s i).subst g)

def Assignment.identity (P : Declarations Γ I) : Assignment P P (Boundary.identity Γ) where
  value _ := .var
  typed _ _ := by rw [Boundary.unit]; exact .refl _

theorem Term.refl_eq {a b : Ty α} {x y : Raw α V .ordinary}
    (m : HasType Γ x a.flat) (n : HasType Γ y b.flat) (u : a = b) (v : x = y) :
    Term.refl (I := I) s m = .refl s n := by
  subst b y
  rw [Subsingleton.elim m n]

theorem Term.unit (P : Declarations Γ I) (t : Term Γ I s) : t.subst (Assignment.identity P) = t := by
  induction t with
  | var => rfl
  | refl => exact refl_eq _ _ (Ty.unit _) (Raw.unit _)
  | encode _ ih => exact congrArg encode ih
  | decode _ ih => exact congrArg decode ih

theorem Term.paste (t : Term Γ I s) : (t.subst f).subst k = t.subst (f.paste k) := by
  induction t with
  | var => rfl
  | refl => exact refl_eq _ _ (Ty.paste _ _ _) (Raw.paste _ _ _)
  | encode _ ih => exact congrArg encode ih
  | decode _ ih => exact congrArg decode ih

def embed : CodeTerm Γ (I .code) → Term Γ I .code
  | .var i => .var i
  | .refl m => .refl .code m

theorem embed_boundary (P : Declarations Γ I) (t : CodeTerm Γ (I .code)) :
    (embed t).boundary P = t.boundary (P .code) := by cases t <;> rfl

include f in
theorem embed_subst (r : CodeTerm.Assignment (P .code) (Q .code) h)
    (e : ∀ i, f.value .code i = embed (r.value i)) (t : CodeTerm Γ (I .code)) :
    (embed t).subst f = embed (t.subst r) := by
  cases t with
  | var i => exact e i
  | refl => rfl

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
