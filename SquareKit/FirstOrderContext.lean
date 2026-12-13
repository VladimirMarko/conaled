import SquareKit.FirstOrderSubstitution

/-! Simultaneous substitutions as maps between the existing compiler contexts.
A substitution `Sub P Γ Δ` supplies the variables of Γ using terms over Δ.
It acts from Δ to Γ on environments. -/
namespace FirstOrderCompiler.Term
variable {P : Ty → Ty → Type} {Γ Δ Θ Ξ : Ctx} {a b : Ty}

namespace Sub

def ident : Sub P Γ Γ := fun v => .var v

def comp (s : Sub P Γ Δ) (t : Sub P Δ Θ) : Sub P Γ Θ :=
  fun v => subst t (s v)

def terminal : Sub P [] Γ := fun v => nomatch v

def drop : Sub P Γ (a :: Γ) := fun v => .var (.there v)

def pair (s : Sub P Γ Δ) (u : Term P Δ a) : Sub P (a :: Γ) Δ
  | _, .here => u
  | _, .there v => s v

theorem terminal_unique (s : Sub P [] Γ) : @Eq (Sub P [] Γ) s terminal := by
  funext _ v
  nomatch v

theorem drop_pair (s : Sub P Γ Δ) (u : Term P Δ a) : @Eq (Sub P Γ Δ) (comp drop (pair s u)) s := rfl

theorem here_pair (s : Sub P Γ Δ) (u : Term P Δ a) : pair s u .here = u := rfl

theorem pair_unique (s : Sub P (a :: Γ) Δ) :
    @Eq (Sub P (a :: Γ) Δ) (pair (comp drop s) (s .here)) s := by
  funext _ v
  cases v <;> rfl

end Sub

private theorem rename_square {r : Ren Γ Δ} {s : Ren Γ Θ} {t : Ren Δ Ξ} {u : Ren Θ Ξ}
    (h : ∀ {c} (v : Var Γ c), t (r v) = u (s v)) (e : Term P Γ a) :
    rename t (rename r e) = rename u (rename s e) := by
  induction e generalizing Δ Θ Ξ with
  | var v => exact congrArg Term.var (h v)
  | letE x y ix iy =>
    simp only [rename, ix h]
    congr 1
    apply iy
    intro c v
    cases v with
    | here => rfl
    | there v => exact congrArg Var.there (h v)
  | unit => rfl
  | pair _ _ ix iy => exact congr (congrArg Term.pair (ix h)) (iy h)
  | fst _ ix => exact congrArg Term.fst (ix h)
  | snd _ ix => exact congrArg Term.snd (ix h)
  | prim p _ ix => exact congrArg (Term.prim p) (ix h)

theorem weaken_rename (r : Ren Γ Δ) (e : Term P Γ a) :
    rename (liftRen (a := b) r) (rename (fun v => .there v) e) =
      rename (fun v => .there v) (rename r e) :=
  rename_square (r := fun v => .there v) (s := r) (t := liftRen r) (u := fun v => .there v) (fun _ => rfl) e

private theorem mixed_square {r : Ren Γ Δ} {s : Sub P Γ Θ} {t : Sub P Δ Ξ} {u : Ren Θ Ξ}
    (h : ∀ {c} (v : Var Γ c), t (r v) = rename u (s v)) (e : Term P Γ a) :
    subst t (rename r e) = rename u (subst s e) := by
  induction e generalizing Δ Θ Ξ with
  | var v => exact h v
  | letE x y ix iy =>
    simp only [rename, subst, ix h]
    congr 1
    apply iy
    intro c v
    cases v with
    | here => rfl
    | there v =>
      simp only [liftRen, liftSub, h, weaken_rename]
  | unit => rfl
  | pair _ _ ix iy => exact congr (congrArg Term.pair (ix h)) (iy h)
  | fst _ ix => exact congrArg Term.fst (ix h)
  | snd _ ix => exact congrArg Term.snd (ix h)
  | prim p _ ix => exact congrArg (Term.prim p) (ix h)

theorem weaken_subst (s : Sub P Γ Δ) (e : Term P Γ a) :
    subst (liftSub (a := b) s) (rename (fun v => .there v) e) =
      rename (fun v => .there v) (subst s e) :=
  mixed_square (fun _ => rfl) e

theorem liftSub_comp (s : Sub P Γ Δ) (t : Sub P Δ Θ) :
    @Eq (Sub P (a :: Γ) (a :: Θ)) (Sub.comp (liftSub s) (liftSub t)) (liftSub (Sub.comp s t)) := by
  funext _ v
  cases v with
  | here => rfl
  | there v => exact weaken_subst t (s v)

theorem subst_comp (s : Sub P Γ Δ) (t : Sub P Δ Θ) (e : Term P Γ a) :
    subst t (subst s e) = subst (Sub.comp s t) e := by
  induction e generalizing Δ Θ <;> simp_all only [subst, liftSub_comp] <;> rfl

theorem liftSub_ident : @Eq (Sub P (a :: Γ) (a :: Γ)) (liftSub Sub.ident) Sub.ident := by
  funext _ v
  cases v <;> rfl

theorem subst_ident (e : Term P Γ a) : subst Sub.ident e = e := by
  induction e <;> simp_all only [subst, liftSub_ident] <;> rfl

/-- Every renaming is a special case of simultaneous substitution. -/
theorem subst_rename_vars (r : Ren Γ Δ) (e : Term P Γ a) :
    subst (fun v => .var (r v)) e = rename r e := by
  induction e generalizing Δ with
  | letE x y ix iy =>
    have h : ∀ {c}, @Eq (Sub P (c :: _) (c :: Δ))
        (liftSub (fun v => .var (r v))) (fun v => .var (liftRen r v)) := by
      intro c
      funext _ v
      cases v <;> rfl
    simp only [subst, rename, h, ix, iy]
  | _ => simp_all only [rename, subst]

namespace Sub

theorem ident_comp (s : Sub P Γ Δ) : @Eq (Sub P Γ Δ) (comp ident s) s := rfl

theorem comp_ident (s : Sub P Γ Δ) : @Eq (Sub P Γ Δ) (comp s ident) s := by
  funext _ v
  exact subst_ident (s v)

theorem assoc (s : Sub P Γ Δ) (t : Sub P Δ Θ) (u : Sub P Θ Ξ) :
    @Eq (Sub P Γ Ξ) (comp (comp s t) u) (comp s (comp t u)) := by
  funext _ v
  exact subst_comp t u (s v)

/-- The old variables are weakened and the new one is read unchanged. -/
theorem lift_pair (s : Sub P Γ Δ) :
    @Eq (Sub P (a :: Γ) (a :: Δ)) (liftSub s) (pair (comp s drop) (.var .here)) := by
  funext _ v
  cases v with
  | here => rfl
  | there v => exact (subst_rename_vars (fun w => .there w) (s v)).symm

variable {B : Type} (m : {x y : Ty} → P x y → Val B x → Val B y)

/-- Read all the supplied components in the same environment. -/
def pull : {G : Ctx} → Sub P G Δ → Val B (context Δ) → Val B (context G)
  | [], _, _ => ()
  | _ :: _, s, ρ => (pull (comp drop s) ρ, eval m (s .here) ρ)

theorem lookup_pull (s : Sub P Γ Δ) (ρ : Val B (context Δ)) (v : Var Γ a) :
    lookup v (pull m s ρ) = eval m (s v) ρ := by
  induction v with
  | here => rfl
  | there v ih => exact ih (comp drop s)

theorem eval_substitution (s : Sub P Γ Δ) (e : Term P Γ a) (ρ : Val B (context Δ)) :
    eval m (subst s e) ρ = eval m e (pull m s ρ) :=
  eval_subst m e s _ _ (fun v => (lookup_pull m s ρ v).symm)

theorem pull_pair (s : Sub P Γ Δ) (e : Term P Δ a) (ρ : Val B (context Δ)) :
    pull m (pair s e) ρ = (pull m s ρ, eval m e ρ) := rfl

theorem env_ext (x y : Val B (context Γ))
    (h : ∀ {c} (v : Var Γ c), lookup v x = lookup v y) : x = y := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih _ _ (fun v => h (.there v))) (h .here)

theorem pull_ident (ρ : Val B (context Γ)) : pull m ident ρ = ρ :=
  env_ext _ _ (fun v => lookup_pull m ident ρ v)

theorem pull_drop (ρ : Val B (context Γ)) (x : Val B a) :
    pull m (drop (a := a) (Γ := Γ)) (ρ, x) = ρ :=
  env_ext _ _ (fun v => lookup_pull m drop (ρ, x) v)

theorem pull_comp (s : Sub P Γ Δ) (t : Sub P Δ Θ) (ρ : Val B (context Θ)) :
    pull m (comp s t) ρ = pull m s (pull m t ρ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact Prod.ext (ih (comp drop s)) (eval_substitution m t (s .here) ρ)

theorem pull_lift (s : Sub P Γ Δ) (ρ : Val B (context Δ)) (x : Val B a) :
    pull m (liftSub (a := a) s) (ρ, x) = (pull m s ρ, x) := by
  rw [lift_pair, pull_pair, pull_comp, pull_drop]
  rfl

end Sub
end FirstOrderCompiler.Term
