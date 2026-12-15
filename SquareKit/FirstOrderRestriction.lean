import SquareKit.FirstOrderSubstitution

/-! Recover a term over a smaller context from an exact weakening.
The partial renaming drops unavailable references and lifts through lets. -/
namespace FirstOrderCompiler.Term
variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {a : Ty}

abbrev PartialRen (Γ Δ : Ctx) := {a : Ty} → Var Γ a → Option (Var Δ a)

def liftPartial (r : PartialRen Γ Δ) : PartialRen (a :: Γ) (a :: Δ)
  | _, .here => some .here
  | _, .there v => (r v).map .there

def restrict {Γ Δ : Ctx} {a : Ty} (r : PartialRen Γ Δ) : Term P Γ a → Option (Term P Δ a)
  | .var v => (r v).map .var
  | .unit => some .unit
  | .pair t u => do return .pair (← restrict r t) (← restrict r u)
  | .fst t => (restrict r t).map .fst
  | .snd t => (restrict r t).map .snd
  | .letE t u => do return .letE (← restrict r t) (← restrict (liftPartial r) u)
  | .prim p t => (restrict r t).map (.prim p)

def forget : PartialRen (a :: Γ) Γ
  | _, .here => none
  | _, .there v => some v

theorem restrict_rename (s : Ren Δ Γ) (r : PartialRen Γ Δ)
    (h : ∀ {i} (v : Var Δ i), r (s v) = some v) (t : Term P Δ a) :
    restrict r (rename s t) = some t := by
  induction t generalizing Γ with
  | letE t u ih jh =>
    rename_i a b
    have e : ∀ {i} (v : Var (a :: _) i), liftPartial r (liftRen s v) = some v := by
      intro i v
      cases v with
      | here => rfl
      | there v => simp [liftRen, liftPartial, h v]
    simp [rename, restrict, ih s r h, jh _ _ e]
  | var v => simp [rename, restrict, h v]
  | unit => rfl
  | pair t u ih jh => simp [rename, restrict, ih s r h, jh s r h]
  | fst t ih | snd t ih | prim _ t ih => simp [rename, restrict, ih s r h]

theorem rename_restrict (s : Ren Δ Γ) (r : PartialRen Γ Δ)
    (h : ∀ {i} (v : Var Γ i) (w : Var Δ i), r v = some w → s w = v)
    (t : Term P Γ a) (u : Term P Δ a) (e : restrict r t = some u) :
    rename s u = t := by
  induction t generalizing Δ with
  | var v =>
    simp only [restrict, Option.map_eq_some_iff] at e
    obtain ⟨w, p, rfl⟩ := e
    simp [rename, h v w p]
  | unit => simp [restrict] at e; cases e; rfl
  | fst t ih | snd t ih | prim _ t ih =>
    simp only [restrict, Option.map_eq_some_iff] at e
    obtain ⟨w, p, rfl⟩ := e
    simp [rename, ih s r h w p]
  | pair t t' ih jh =>
    simp [restrict, Option.bind_eq_some_iff] at e
    obtain ⟨x, p, y, q, rfl⟩ := e
    simp [rename, ih s r h x p, jh s r h y q]
  | letE t t' ih jh =>
    simp [restrict, Option.bind_eq_some_iff] at e
    obtain ⟨x, p, y, q, rfl⟩ := e
    rw [rename, ih s r h x p]
    congr 1
    refine jh _ _ ?_ _ q
    intro i v w l
    cases v with
    | here => simp [liftPartial] at l; cases l; rfl
    | there v =>
      simp [liftPartial] at l
      obtain ⟨w', p', rfl⟩ := l
      exact congrArg Var.there (h v w' p')

/-- Removing the newest slot succeeds precisely for syntactic weakenings. -/
theorem forget_iff {b : Ty} (t : Term P (b :: Γ) a) (u : Term P Γ a) :
    restrict forget t = some u ↔ rename (fun v => .there v) u = t := by
  constructor
  · apply rename_restrict
    intro i v w e
    cases v with
    | here => cases e
    | there v => cases e; rfl
  · rintro rfl
    exact restrict_rename (fun v => .there (b := b) v) forget (fun _ => rfl) u

end FirstOrderCompiler.Term
