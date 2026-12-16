import SquareKit.FirstOrderCartesian

/-! Evaluate by substitution in the proof quotient. Compare the resulting
model with semantic agreement, and discharge just the structural axioms
when the original theory can prove each of them. -/

namespace FirstOrderCompiler.Equation.Cartesian
open Term Representation
variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {a b : Ty} {I : Type} (A : I → Equation P)

def env : {Δ : Ctx} → Sub P Δ Γ → Val (Carrier A Γ) (context Δ)
  | [], _ => ()
  | _ :: _, s => (env (Sub.comp Sub.drop s), denote A (s .here))

theorem entry (s : Sub P Δ Γ) (i : Var Δ a) :
    lookup i (env A s) = denote A (s i) := by
  induction i with
  | here => rfl
  | there i ih => exact ih (Sub.comp Sub.drop s)

theorem environments (ρ : Val (Carrier A Γ) (context Δ)) :
    ∃ s : Sub P Δ Γ, env A s = ρ := by
  induction Δ with
  | nil => exact ⟨Sub.terminal, rfl⟩
  | cons a Δ ih =>
    obtain ⟨s, h⟩ := ih ρ.1
    obtain ⟨t, e⟩ := onto_denote A a ρ.2
    exact ⟨Sub.pair s t, Prod.ext h e⟩

theorem extend_sub (s : Sub P Δ Γ) (t : Term P Γ a) :
    @Eq (Sub P (a :: Δ) Γ) (Sub.comp (liftSub s) (single t)) (Sub.pair s t) := by
  funext _ i
  cases i with
  | here => rfl
  | there i =>
    change subst (single t) (rename (fun v => .there v) (s i)) = _
    exact Reduction.cancel t (s i)

theorem compute (x : Term P Δ a) (s : Sub P Δ Γ) :
    eval (act A) x (env A s) = denote A (subst s x) := by
  induction x with
  | var i => exact entry A s i
  | unit => rfl
  | fst _ ih => exact congrArg Prod.fst (ih s)
  | snd _ ih => exact congrArg Prod.snd (ih s)
  | prim f x ih => exact (congrArg (act A f) (ih s)).trans (act_denote A f _)
  | pair x y ih jh => exact (Prod.ext (ih s) (jh s)).trans (denote_pair A _ _).symm
  | letE x y ih jh =>
    rw [eval, ih s, subst, same A (zero (.beta _ _)), subst_comp, extend_sub]
    exact jh (Sub.pair s (subst s x))

theorem lawful (Γ : Ctx) : Relative.Lawful A (act (Γ := Γ) A) := by
  intro i ρ
  obtain ⟨s, rfl⟩ := environments A ρ
  rw [compute, compute]
  exact same A (replace (zero (.law (A := plus A) (.inl i))) s)

theorem complete (e : Equation P) :
    (∀ m : Model A, Holds m.meaning e) ↔ Nonempty (Proof (plus A) e) := by
  constructor
  · intro h
    have law := h ⟨Carrier A e.ctx, act A, lawful A e.ctx⟩ (env A Sub.ident)
    change eval (act A) e.lhs (env A Sub.ident) = eval (act A) e.rhs (env A Sub.ident) at law
    rw [compute, compute, subst_ident, subst_ident] at law
    exact readback A law
  · rintro ⟨p⟩ m
    exact sound _ (lawful_plus m.valid) p

end FirstOrderCompiler.Equation.Cartesian

namespace FirstOrderCompiler.Equation.Cartesian
open Term Representation

variable {P Q : Ty → Ty → Type} {Γ : Ctx} {I J : Type} (A : I → Equation P)

theorem setoid_eq (Γ : Ctx) : provable A Γ = Relative.agreement A Γ := by
  apply Setoid.ext
  intro x y
  rw [show (provable A Γ).r x y = Nonempty (Proof (plus A) (equate x y)) from rfl,
    ← complete]
  exact ⟨fun h B op l => h ⟨B, op, l⟩, fun h m => h _ m.meaning m.valid⟩

variable {A} {D : J → Equation Q}

def images (i : Interpretation P Q) (p : ∀ k, Proof (plus D) (image i (A k))) :
    ∀ k, Proof (plus D) (image i (plus A k))
  | .inl j => p j
  | .inr none => zero (.law (A := plus D) (.inr none))
  | .inr (some ab) => zero (.law (A := plus D) (.inr (some ab)))

theorem restricts_iff (i : Interpretation P Q) :
    Relative.Restricts A D i ↔ ∀ k, Nonempty (Proof (plus D) (image i (A k))) := by
  simp only [← complete]
  exact ⟨fun h k m => h m k,
    fun h m k => h k m⟩

end FirstOrderCompiler.Equation.Cartesian

namespace FirstOrderCompiler.Equation.Cartesian
open Term Representation FirstOrderRelations

variable {P : Ty → Ty → Type} {Γ : Ctx} {I : Type} (A : I → Equation P)

def compareClasses (Γ : Ctx) : Carrier A Γ ≃ Relative.Free A Γ :=
  Quotient.congrRight (fun _ _ => by rw [setoid_eq])

theorem compare_mk (t : Code P Γ) :
    compareClasses A Γ (Quotient.mk (provable A Γ) t) =
      Quotient.mk (Relative.agreement A Γ) t := rfl

theorem compare_pack (a : Ty) (x : Val (Code P Γ) a) :
    mapVal (compareClasses A Γ) a (Relative.pack (provable A Γ) a x) =
      Relative.pack (Relative.agreement A Γ) a x := by
  induction a with
  | unit => rfl
  | base => exact compare_mk A x
  | prod a b ih jh => exact Prod.ext (ih _) (jh _)

theorem compare_preserves : Preserves (act A) (Relative.freeOp A) (compareClasses A Γ) := by
  intro a b f x
  obtain ⟨z, rfl⟩ := Relative.onto _ _ x
  rw [compare_pack]
  exact ((congrArg (mapVal (compareClasses A Γ) b) ((liftOp A f).property z)).trans
    (compare_pack A b (syntaxOp f z))).trans ((Relative.operation A f).property z).symm
end FirstOrderCompiler.Equation.Cartesian

namespace FirstOrderCompiler.Equation.Cartesian

variable {P : Ty → Ty → Type} {I J : Type} {A : I → Equation P} {D : J → Equation P}
    {e : Equation P} {ps : List (Equation P)}

theorem replay_step (r : Step A ps e)
    (laws : ∀ i ∈ r.used, Nonempty (Proof D (A i)))
    (premises : ∀ i : Fin ps.length, Nonempty (Proof D (ps.get i))) :
    Nonempty (Proof D e) := by
  cases r with
  | law i => exact laws i (by simp [Step.used])
  | refl t => exact ⟨zero (.refl t)⟩
  | fst t u => exact ⟨zero (.fst t u)⟩
  | snd t u => exact ⟨zero (.snd t u)⟩
  | beta t u => exact ⟨zero (.beta t u)⟩
  | symm x y => exact (premises 0).map flip
  | trans x y z =>
    obtain ⟨p⟩ := premises 0
    exact (premises 1).map (chain p)
  | inst x y s => exact (premises 0).map (fun p => replace p s)
  | use x y u => exact (premises 0).map (one (.use x y u))

theorem replay (p : Proof A e) (laws : ∀ i ∈ used p, Nonempty (Proof D (A i))) :
    Nonempty (Proof D e) := by
  induction p with
  | hyp z => nomatch z
  | rule r ds ih =>
    rw [used] at laws
    apply replay_step r.step (fun i m => laws i (List.mem_append_left _ m))
    intro j
    apply ih j
    intro i m
    exact laws i (List.mem_append_right _ (List.mem_flatten.mpr
      ⟨used (ds j), List.mem_ofFn.mpr ⟨j, rfl⟩, m⟩))

def Complete (A : I → Equation P) : Prop :=
  ∀ e, (∀ m : Model A, Holds m.meaning e) → Nonempty (Proof A e)

theorem criterion : Complete A ↔ Nonempty (Proof A point) ∧
    ∀ a b, Nonempty (Proof A (splitPair a b)) := by
  constructor
  · intro h
    exact ⟨h _ (fun _ _ => rfl), fun a b => h _ (fun _ _ => rfl)⟩
  · rintro ⟨u, p⟩ e h
    obtain ⟨d⟩ := (complete A e).mp h
    refine replay d ?_
    rintro (i|_|⟨a, b⟩) _
    · exact ⟨zero (.law i)⟩
    · exact u
    · exact p a b
end FirstOrderCompiler.Equation.Cartesian
