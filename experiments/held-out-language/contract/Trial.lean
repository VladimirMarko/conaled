import Mathlib.Logic.Function.Basic

/-! How many crossings per row suffice for exact recovery? -/
namespace WeavingContract

/-- Interpret earlier counts in the host. Keep the two new slots distinct. -/
inductive Count (Γ : Type) where
  | param (f : Γ → Nat)
  | row
  | col
  | add (a b : Count Γ)
  | twice (a : Count Γ)

variable {Γ Δ Θ : Type}

def Count.eval (x : Γ) (i j : Nat) : Count Γ → Nat
  | .param f => f x
  | .row => i
  | .col => j
  | .add a b => a.eval x i j + b.eval x i j
  | .twice a => 2 * a.eval x i j

def Count.subst (σ : Δ → Γ) : Count Γ → Count Δ
  | .param f => .param (f ∘ σ)
  | .row => .row
  | .col => .col
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .twice a => .twice (a.subst σ)

theorem Count.subst_id (a : Count Γ) : a.subst id = a := by
  induction a <;> simp_all [subst]

theorem Count.subst_comp (a : Count Γ) (σ : Δ → Γ) (τ : Θ → Δ) :
    (a.subst σ).subst τ = a.subst (σ ∘ τ) := by
  induction a <;> simp_all [subst, Function.comp_assoc]

theorem Count.eval_subst (a : Count Γ) (σ : Δ → Γ) (x : Δ) (i j : Nat) :
    (a.subst σ).eval x i j = a.eval (σ x) i j := by
  induction a <;> simp_all [subst, eval]

/-- Constants for either thread are represented by parity of 0 and 1. -/
structure Wedge (Γ : Type) where
  height : Γ → Nat
  body : Count Γ

def Wedge.subst (w : Wedge Γ) (σ : Δ → Γ) : Wedge Δ :=
  ⟨w.height ∘ σ, w.body.subst σ⟩

theorem Wedge.subst_id (w : Wedge Γ) : w.subst id = w := by
  simp [subst, Count.subst_id]

theorem Wedge.subst_comp (w : Wedge Γ) (σ : Δ → Γ) (τ : Θ → Δ) :
    (w.subst σ).subst τ = w.subst (σ ∘ τ) := by
  simp [subst, Count.subst_comp, Function.comp_assoc]

abbrev Draft (A : Type) (h : Nat) := (i : Fin h) → Fin (i.val + 1) → A

def Wedge.read {A : Type} (w : Wedge Γ) (meaning : Bool → A) (x : Γ) :
    Draft A (w.height x) :=
  fun i j => meaning (w.body.eval x i j % 2 == 0)

variable {A B C : Type} {h : Nat}

theorem Wedge.read_subst (w : Wedge Γ) (σ : Δ → Γ) (meaning : Bool → A) (x : Δ) :
    (w.subst σ).read meaning x = w.read meaning (σ x) := by
  funext i j
  simp [read, subst, Count.eval_subst]

def translate (f : A → B) (d : Draft A h) : Draft B h := fun i j => f (d i j)

theorem Wedge.preserve (w : Wedge Γ) (x : Γ) (a : Bool → A) (b : Bool → B)
    (f : A → B) (hf : ∀ t, f (a t) = b t) :
    translate f (w.read a x) = w.read b x := by
  funext i j
  exact hf _

theorem Wedge.preserve_comp (w : Wedge Γ) (x : Γ) (a : Bool → A) (b : Bool → B)
    (c : Bool → C) (f : A → B) (g : B → C)
    (hf : ∀ t, f (a t) = b t) (hg : ∀ t, g (b t) = c t) :
    translate g (translate f (w.read a x)) = w.read c x :=
  (congrArg (translate g) (w.preserve x a b f hf)).trans (w.preserve x b c g hg)

inductive Thread where
  | warp
  | weft

inductive Card where
  | hole
  | solid

def top (b : Bool) : Thread := if b then .warp else .weft
def raiseWarp : Thread → Bool
  | .warp => true
  | .weft => false

def punch (b : Bool) : Card := if b then .hole else .solid

theorem Wedge.cards (w : Wedge Γ) (x : Γ) :
    translate punch (translate raiseWarp (w.read top x)) = w.read punch x :=
  w.preserve_comp x top id punch raiseWarp punch (by intro t; cases t <;> rfl) (fun _ => rfl)

def repair : Wedge Nat := ⟨id, .add (.add (.param id) .row) .col⟩
def forward := (repair.subst Nat.succ).subst (fun n => 2 * n)
def backward := (repair.subst (fun n => 2 * n)).subst Nat.succ

theorem forward_result :
    forward.height 1 = 3 ∧ forward.body.eval 1 2 1 = 6 ∧
      forward.read id 1 ⟨2, by decide⟩ ⟨1, by decide⟩ = true ∧
      translate punch (translate raiseWarp (forward.read top 1))
        ⟨2, by decide⟩ ⟨1, by decide⟩ = .hole := by
  rw [forward.cards]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem backward_result :
    backward.height 1 = 4 ∧ backward.body.eval 1 2 1 = 7 ∧
      backward.read id 1 ⟨2, by decide⟩ ⟨1, by decide⟩ = false ∧
      translate punch (translate raiseWarp (backward.read top 1))
        ⟨2, by decide⟩ ⟨1, by decide⟩ = .solid := by
  rw [backward.cards]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The planning view keeps each width and the warp decision at the left edge. -/
def plan (d : Draft Bool h) (i : Fin h) : Nat × Bool := (i.val + 1, d i 0)

def omitColumn : Wedge Nat := ⟨id, .add (.param id) .row⟩

theorem plan_eq (x : Nat) :
    plan (repair.read id x) = plan (omitColumn.read id x) := rfl

def atThree (a : Count Nat) : Draft Bool 3 := (Wedge.mk id a).read id 3

def selected (a : Count Nat) : Bool := atThree a 2 1

def schedule (a : Count Nat) : Fin 3 → Nat × Bool := plan (atThree a)

/-- Keeping every width and the first decision per row can lose the chosen lift.
Both inputs are in the stated source grammar. -/
theorem not_selected_factorsThrough_schedule :
    ¬ Function.FactorsThrough selected schedule := by
  intro hf
  have he : true = false := hf (a := repair.body) (b := omitColumn.body) (plan_eq 3)
  cases he

theorem no_size_decoder :
    ¬ ∃ decode : (Fin 3 → Nat) → Bool,
      ∀ a, decode (fun i => (schedule a i).1) = selected a := by
  rintro ⟨decode, hdec⟩
  apply not_selected_factorsThrough_schedule
  intro a b hab
  rw [← hdec a, ← hdec b, hab]

/-- The client sum is symmetric in the two local arguments. This check is not. -/
theorem distinguish_slots :
    selected (Count.row.subst Nat.succ) = true ∧
      selected (Count.col.subst Nat.succ) = false := ⟨rfl, rfl⟩

theorem empty_unique (d e : Draft A 0) : d = e := funext fun i => Fin.elim0 i

/-- Only valid columns are sampled, including in the row of width one. -/
abbrev Sample (A : Type) (h : Nat) :=
  (i : Fin h) → Fin (min (i.val + 1) 2) → A

def sample (d : Draft A h) : Sample A h :=
  fun i j => d i ⟨j, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩

def expand (s : Sample A h) : Draft A h :=
  fun i j => s i ⟨j.val % 2, Nat.lt_min.mpr
    ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) j.isLt, Nat.mod_lt _ (by decide)⟩⟩

theorem Count.eval_mod_two (a : Count Γ) (x : Γ) (i j : Nat) :
    a.eval x i (j % 2) % 2 = a.eval x i j % 2 := by
  induction a with
  | param | row => rfl
  | col => exact Nat.mod_mod _ _
  | add a b ha hb =>
    simp only [eval]
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  | twice a =>
    simp only [eval, Nat.mul_mod_right]

theorem Wedge.expand_sample_read (w : Wedge Γ) (meaning : Bool → A) (x : Γ) :
    expand (sample (w.read meaning x)) = w.read meaning x := by
  funext i j
  simp only [expand, sample, read, Count.eval_mod_two]

theorem Wedge.expand_sample_subst (w : Wedge Γ) (meaning : Bool → A) (x : Δ) (σ : Δ → Γ) :
    expand (sample ((w.subst σ).read meaning x)) = w.read meaning (σ x) :=
  ((w.subst σ).expand_sample_read meaning x).trans (w.read_subst σ meaning x)

/-- For two drafts from the grammar it suffices to compare the sampled cells. -/
theorem agree_of_sample_eq (height : Γ → Nat) (u v : Count Γ) (x : Γ) (a b : Bool → A)
    (hs : sample ((Wedge.mk height u).read a x) = sample ((Wedge.mk height v).read b x)) :
    (Wedge.mk height u).read a x = (Wedge.mk height v).read b x :=
  ((Wedge.mk height u).expand_sample_read a x).symm.trans
    ((congrArg expand hs).trans ((Wedge.mk height v).expand_sample_read b x))

theorem sample_distinguishes : sample (repair.read id 3) ≠ sample (omitColumn.read id 3) := by
  intro he
  have eq := agree_of_sample_eq id repair.body omitColumn.body 3 id id he
  have hbad : true = false := congrArg (fun d : Draft Bool 3 => d 2 1) eq
  cases hbad

theorem repair_last :
    expand (sample (forward.read punch 1)) ⟨2, by decide⟩ ⟨2, by decide⟩ = .solid := by
  rw [forward.expand_sample_read]
  rfl

/-- An extra test for column two breaks recovery from the first two columns. -/
def third : Draft Bool 3 := fun _ j => j.val == 2

theorem sample_third : sample third = sample (fun _ _ => false : Draft Bool 3) := by
  funext i j
  have hj := Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)
  simp [sample, third, Nat.ne_of_lt hj]

theorem no_general_decoder :
    ¬ ∃ decode : Sample Bool 3 → Draft Bool 3, ∀ d, decode (sample d) = d := by
  rintro ⟨decode, hdec⟩
  have he := (hdec third).symm.trans ((congrArg decode sample_third).trans (hdec _))
  have hbad : true = false := congrArg (fun d : Draft Bool 3 => d 2 2) he
  cases hbad

end WeavingContract
