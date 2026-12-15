import Reader

/-! An occurrence path enters at most one binder. Matching its domain and index
lets the body move into the same context without a general substitution. -/

namespace Auxiliary
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

inductive Side where
  | fn | arg | body
  deriving DecidableEq

def select (env : Snapshot) (n : Name) : Option E := do
  let some info := env n | none
  guard (supports true n info)
  CoreSyntax.Expr.ofLean (← info.value? true)

def step (n : Name) (v : E) : Option E → E → Option E
  | none, .const k [] => if k = n then some v else none
  | some ty, .app (.const k []) (.bvar 0) =>
    match v with
    | .lam a body => if k = n ∧ a = ty then some body else none
    | _ => none
  | _, _ => none

def expand (n : Name) (v : E) : List Side → Option E → E → Option E
  | [], Γ, e => step n v Γ e
  | .fn :: rest, Γ, .app f x => return .app (← expand n v rest Γ f) x
  | .arg :: rest, Γ, .app f x => return .app f (← expand n v rest Γ x)
  | .body :: rest, none, .lam ty x => return .lam ty (← expand n v rest (some ty) x)
  | _, _, _ => none

inductive Replaces (n : Name) (v : E) : List Side → Option E → E → E → Prop where
  | zero : Replaces n v [] none (.const n []) v
  | one (h : v = .lam a t) : Replaces n v [] (some a) (.app (.const n []) (.bvar 0)) t
  | fn (h : Replaces n v rest Γ f g) : Replaces n v (.fn :: rest) Γ (.app f x) (.app g x)
  | arg (h : Replaces n v rest Γ x y) : Replaces n v (.arg :: rest) Γ (.app f x) (.app f y)
  | body (h : Replaces n v rest (some a) x y) :
      Replaces n v (.body :: rest) none (.lam a x) (.lam a y)

theorem step_sound {n v Γ e x} (h : step n v Γ e = some x) : Replaces n v [] Γ e x := by
  unfold step at h
  split at h
  · split at h <;> simp_all
    exact .zero
  · split at h
    · split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        cases h
        exact .one rfl
      · contradiction
    · contradiction
  · contradiction

theorem expand_sound {n v p Γ e x} (h : expand n v p Γ e = some x) : Replaces n v p Γ e x := by
  induction p generalizing Γ e x with
  | nil => exact step_sound h
  | cons dir rest ih =>
    unfold expand at h
    split at h <;> try contradiction
    all_goals
      rename_i eq
      cases eq
      obtain ⟨y,hy,hx⟩ := Option.bind_eq_some_iff.mp h
      cases hx
      constructor
      exact ih hy

end Auxiliary
