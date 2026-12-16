import Examples.BranchingTable

/-! Bounded search and a sufficient condition for an exact cutoff. -/
namespace Branching

set_option autoImplicit false
set_option warningAsError true

variable {I A B : Type}
variable (R : A → B → Prop) (a : Model I A) (b : Model I B)

def start : Env A B Unit Unit (Inputs R) :=
  fun v => (fun _ => v.val.1, fun _ => v.val.2)

def Fails (k : Nat) (t : Term I (Inputs R)) :=
  Fits k t ∧ ¬ R (a.eval (fun v => v.val.1) t) (b.eval (fun v => v.val.2) t)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [DecidableRel R] (os : List I) (vs : List (Inputs R)) (k : Nat)

/-- The returned program is a counterexample on the projections from
`Inputs R`. Supply exhaustive lists of letters and related pairs to interpret
`none` as success at depth `k` (`pass_iff`). -/
def search : Option (Term I (Inputs R)) :=
  ((table a b os k vs (start R)).find? fun r => !decide (R (r.1.1 ()) (r.1.2 ()))).map Prod.snd

theorem failure {t : Term I (Inputs R)} (h : search R a b os vs k = some t) :
    Fails R a b k t := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨fits,eq⟩ := valid a b os k vs (start R) r (List.mem_of_find?_eq_some hr)
  have bad := List.find?_some hr
  rw [← eq] at bad
  exact ⟨fits,of_decide_eq_false ((Bool.not_eq_true' _).mp bad)⟩

theorem pass_iff (all : ∀ i, i ∈ os) (hv : ∀ v, v ∈ vs) :
    search R a b os vs k = none ↔ Preserves R a b k := by
  rw [← test_iff]
  constructor
  · intro h t ht
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (contains a b os all k vs hv (start R) t ht)
    have good := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) r hr
    rw [eq] at good
    exact of_decide_eq_true (by simpa using good :
      decide (R ((read a b (start R) t).1 ()) ((read a b (start R) t).2 ())) = true)
  · intro h
    cases g : search R a b os vs k with
    | none => rfl
    | some t =>
      obtain ⟨ht,fail⟩ := failure R a b os vs k g
      exact (fail (h t ht)).elim

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps SquareKit.FiniteGeneration.Frontier

set_option autoImplicit false
set_option warningAsError true

variable {I A B : Type}
variable (R : A → B → Prop) (a : Model I A) (b : Model I B)

def AllDepths :=
  ∀ (V : Type) (ρ : V → A) (τ : V → B), (∀ x, R (ρ x) (τ x)) →
    ∀ t : Term I V, R (a.eval ρ t) (b.eval τ t)

/-- All related unary pairs have simultaneous representatives at the
specified depth with one extra variable. -/
def Realizes (k : Nat) := ∀ (f : A → A) (g : B → B),
    (∀ x y, R x y → R (f x) (g y)) →
    ∃ t : Term I (Extended 1 (Inputs R)), Fits k t ∧
      read a b (lift (start R)) t = (f ∘ Prod.fst, g ∘ Prod.fst)

theorem cutoff {k : Nat} (full : Realizes R a b k) :
    Preserves R a b (k+1) ↔ AllDepths R a b := by
  refine ⟨fun h => transfer (signature I) A B R a.actions b.actions ?_,
    fun h V ρ τ e t _ => h V ρ τ e t⟩
  have run := (test_iff R a b _).mpr h
  intro s
  change Symbol I at s
  cases s with
  | change i =>
    intro p q rel
    let x : Inputs R := ⟨(p (0 : Fin 1) Fin.elim0,q (0 : Fin 1) Fin.elim0),rel (0 : Fin 1) Fin.elim0 Fin.elim0 (fun j => j.elim0)⟩
    have g := run (change i (.var x)) (fits_change _ (by simp [Fits]))
    exact g
  | binary =>
    intro p q rel
    let x (i : Fin 2) : Inputs R := ⟨(p i Fin.elim0,q i Fin.elim0),rel i Fin.elim0 Fin.elim0 (fun j => j.elim0)⟩
    have g := run (branch (.var (x 0)) (.var (x 1)))
      (fits_branch (by simp [Fits]) (by simp [Fits]))
    exact g
  | inspect =>
    intro p q rel
    let f := fun x => p (0 : Fin 1) (fun _ => x)
    let g := fun y => q (0 : Fin 1) (fun _ => y)
    obtain ⟨t,ht,eq⟩ := full f g fun x y e =>
      rel (0 : Fin 1) (fun _ => x) (fun _ => y) (fun _ => e)
    have ok := run (bindOne t) (fits_bind ht)
    change R ((read a b (start R) (bindOne t)).1 ()) ((read a b (start R) (bindOne t)).2 ()) at ok
    rw [read_bind,eq] at ok
    exact ok

theorem realizes_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (os : List I) (vs : List (Inputs R)) (all : ∀ i, i ∈ os) (hv : ∀ v, v ∈ vs) (k : Nat) :
    Realizes R a b k ↔ ∀ (f : A → A) (g : B → B),
      (∀ x y, R x y → R (f x) (g y)) →
      (f ∘ Prod.fst, g ∘ Prod.fst) ∈ keys (table a b os k
        (.inl (0 : Fin 1) :: vs.map Sum.inr) (lift (start R))) := by
  constructor
  · intro h f g rel
    obtain ⟨t,ht,eq⟩ := h f g rel
    rw [← eq]
    apply contains _ _ _ all _ _ _ _ _ ht
    intro v
    cases v with
    | inl i => rw [Subsingleton.elim i 0]; exact List.mem_cons_self
    | inr v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv v,rfl⟩)
  · intro h f g rel
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (h f g rel)
    obtain ⟨fits,ev⟩ := valid a b os k _ _ r hr
    exact ⟨r.2,fits,ev.trans eq⟩

def bit (inspect : (Bool → Bool) → Bool) : Model Unit Bool where
  change _ := Bool.not
  combine := Bool.and
  inspect := inspect

theorem bit_cutoff (p q : (Bool → Bool) → Bool) :
    Preserves Eq (bit p) (bit q) 1 ↔ AllDepths Eq (bit p) (bit q) := by
  apply cutoff
  intro f g rel
  have eq : f = g := funext fun x => rel x x rfl
  subst g
  have cases4 : f = id ∨ f = Bool.not ∨ f = (fun _ => true) ∨ f = (fun _ => false) := by
    have u : ∀ j : Bool → Bool, j = id ∨ j = Bool.not ∨
        j = (fun _ => true) ∨ j = (fun _ => false) := by decide
    exact u f
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact ⟨.var (.inl 0), by simp [Fits],rfl⟩
  · exact ⟨change () (.var (.inl 0)), fits_change _ (by simp [Fits]),rfl⟩
  · exact ⟨.var (.inr ⟨(true,true),rfl⟩),by simp [Fits],rfl⟩
  · exact ⟨.var (.inr ⟨(false,false),rfl⟩),by simp [Fits],rfl⟩

end Branching
