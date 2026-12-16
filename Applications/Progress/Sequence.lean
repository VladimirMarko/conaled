import SquareKit.PartialSpine.DemandZip
import Applications.Progress.SpineObservations
import SquareKit.PartialSpine.Filter

/-! Sequence observations forget finite silent work and retain completed ends. -/
set_option autoImplicit false
set_option warningAsError true

namespace Progress.Sequence
open SquareKit PartialSpine Order

universe u
variable {S A B : Type u}

/-- Returning none observes completion. Continuing silently is a distinct step. -/
abbrev Step (S A : Type u) := Machine S (Option (A × S))

def observe (p : Step S A) : Nat → S → PartialSpine A
  | 0, _ => .bottom
  | n+1, s =>
    match p s with
    | .inl none => .nil
    | .inl (some (a,t)) => .cons a (observe p n t)
    | .inr t => observe p n t

theorem observe_mono (p : Step S A) (s : S) : Monotone (fun n => observe p n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero => exact bot_le
  | succ n ih =>
    conv_rhs => rw [observe]
    conv_lhs => rw [observe]
    generalize p s = x
    rcases x with (_|⟨a,t⟩)|t
    · exact le_rfl
    · exact Below.cons a (ih t)
    · exact ih t

def meaning (p : Step S A) (s : S) : Observations A where
  carrier := {q | ∃ n, q ≤ observe p n s}
  lower' := by
    rintro _ _ h ⟨n,k⟩
    exact ⟨n,le_trans h k⟩
  nonempty' := ⟨.bottom,0,le_rfl⟩
  directed' := by
    rintro _ ⟨n,h⟩ _ ⟨m,k⟩
    exact ⟨_,⟨max n m,le_rfl⟩,le_trans h (observe_mono p s (Nat.le_max_left n m)),
      le_trans k (observe_mono p s (Nat.le_max_right n m))⟩

theorem meaning_lub (p : Step S A) (s : S) :
    IsLUB (Set.range fun n => Ideal.principal (observe p n s)) (meaning p s) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact Ideal.principal_le_iff.mpr ⟨n,le_rfl⟩
  · rintro I h q ⟨n,e⟩
    exact h ⟨n,rfl⟩ (Ideal.mem_principal.mpr e)

def through (f : A → Option B) (p : Step S A) : Step S B := fun s =>
  match p s with
  | .inl none => .inl none
  | .inr t => .inr t
  | .inl (some (a,t)) =>
    match f a with
    | none => .inr t
    | some b => .inl (some (b,t))

theorem through_square (f : A → Option B) (F : Observations A → Observations B)
    (cont : ScottContinuous F) (unknown : F ⊥ = ⊥)
    (done : F (Ideal.principal .nil) = Ideal.principal .nil)
    (step : ∀ a I, F (Observations.cons a I) =
      match f a with | none => F I | some b => Observations.cons b (F I))
    (p : Step S A) (s : S) :
    meaning (through f p) s = F (meaning p s) := by
  have each (n : Nat) (t : S) : F (Ideal.principal (observe p n t)) =
      Ideal.principal (observe (through f p) n t) := by
    induction n generalizing t with
    | zero => exact unknown
    | succ n ih =>
      rw [observe, observe, through]
      generalize p t = x
      rcases x with (_|⟨a,v⟩)|v
      · exact done
      · simp only [← Observations.cons_principal, step, ih]
        cases f a <;> simp [Observations.cons_principal]
      · exact ih v
  have mono := IdealCompletion.principal_monotone.comp (observe_mono p s)
  have h := cont (Set.range_nonempty _) mono.directed_le.directedOn_range (meaning_lub p s)
  rw [← Set.range_comp] at h
  simp only [Function.comp_def, each] at h
  exact (meaning_lub _ _).unique h

theorem map_square (f : A → B) (p : Step S A) (s : S) :
    meaning (through (some ∘ f) p) s = Observations.map f (meaning p s) :=
  through_square (some ∘ f) _ (Observations.map_continuous f) (Observations.map_bottom f)
    (Observations.map_nil f) (Observations.map_cons f) p s

theorem filter_square (test : A → Bool) (p : Step S A) (s : S) :
    meaning (through (fun a => if test a then some a else none) p) s =
      Observations.filter (some ∘ test) (meaning p s) := by
  apply through_square _ _ (Observations.filter_continuous _) (Observations.filter_bottom _)
    (Observations.filter_nil _)
  intro a I
  rw [Observations.filter_cons]
  cases h : test a <;> simp [Observations.filterStep, h]

end Progress.Sequence

/-! Compare one left-first machine with two independently clocked inputs. -/

namespace Progress.Sequence
open SquareKit PartialSpine
universe u
variable {S T A B : Type u}

structure Cursor (S T A : Type u) where
  left : S
  right : T
  held : Option A

variable (p : Step S A) (q : Step T B)

def pair : Step (Cursor S T A) (A × B)
  | ⟨s,t,none⟩ => match p s with
    | .inl none => .inl none
    | .inl (some (a,v)) => .inr ⟨v,t,some a⟩
    | .inr v => .inr ⟨v,t,none⟩
  | ⟨s,t,some a⟩ => match q t with
    | .inl none => .inl none
    | .inl (some (b,w)) => .inl (some ((a,b),⟨s,w,none⟩))
    | .inr w => .inr ⟨s,w,some a⟩

def pending (o : Option A) (x : PartialSpine A) :=
  match o with
  | none => x
  | some a => cons a x

theorem upper (s : S) (t : T) (o : Option A) (n : Nat) :
    observe (pair p q) n ⟨s,t,o⟩ ≤ zipLeft (pending o (observe p n s)) (observe q n t) := by
  induction n generalizing s t o with
  | zero => exact bot_le
  | succ n ih =>
    cases o with
    | none =>
      apply le_trans _ (zipLeft_mono_right _ (observe_mono q t (Nat.le_succ n)))
      rw [observe, pair, pending, observe]
      generalize p s = x
      rcases x with (_|⟨a,v⟩)|v
      · exact le_rfl
      · exact ih v t (some a)
      · exact ih v t none
    | some a =>
      apply le_trans _ (zipLeft_mono_left _ (Below.cons a (observe_mono p s (Nat.le_succ n))))
      rw [observe, pair]
      conv_rhs => rw [observe.eq_2 q]
      generalize q t = x
      rcases x with (_|⟨b,w⟩)|w
      · exact le_rfl
      · exact Below.cons (a,b) (ih s w none)
      · exact ih s w (some a)

theorem lower (s : S) (t : T) (o : Option A) (m n : Nat) :
    zipLeft (pending o (observe p m s)) (observe q n t) ≤ observe (pair p q) (m+n) ⟨s,t,o⟩ := by
  induction m using Nat.strong_induction_on generalizing s t o n with
  | h m left =>
    induction n using Nat.strong_induction_on generalizing t o with
    | h n right =>
      cases o with
      | none =>
        cases m with
        | zero => exact bot_le
        | succ m =>
          rw [Nat.succ_add, observe, pending]
          conv_rhs => rw [observe, pair]
          generalize p s = x
          rcases x with (_|⟨a,v⟩)|v
          · exact le_rfl
          · exact left m (Nat.lt_succ_self m) v t (some a) n
          · exact left m (Nat.lt_succ_self m) v t none n
      | some a =>
        cases n with
        | zero => exact bot_le
        | succ n =>
          rw [observe.eq_2 q, Nat.add_succ]
          conv_rhs => rw [observe, pair]
          generalize q t = x
          rcases x with (_|⟨b,w⟩)|w
          · exact le_rfl
          · exact Below.cons (a,b) (right n (Nat.lt_succ_self n) w none)
          · exact right n (Nat.lt_succ_self n) w (some a)

theorem pair_square (s : S) (t : T) :
    meaning (pair p q) ⟨s,t,none⟩ = Observations.zipLeft (meaning p s) (meaning q t) := by
  apply SetLike.ext
  intro x
  rw [Observations.mem_zipLeft]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,⟨n,le_rfl⟩,_,⟨n,le_rfl⟩,le_trans h (upper p q s t none n)⟩
  · rintro ⟨u, ⟨m,h⟩, v, ⟨n,k⟩, e⟩
    exact ⟨m+n, le_trans e (le_trans (zipLeft_mono_left v h)
      (le_trans (zipLeft_mono_right _ k) (lower p q s t none m n)))⟩

end Progress.Sequence

namespace Progress.Sequence
open SquareKit PartialSpine

universe u
variable {S T A : Type u} {p : Step S A} {q : Step T A}

/-- Exact time simulation includes silence and completion. -/
def Simulates (p : Step S A) (q : Step T A) (f : S → T) :=
  ∀ s, q (f s) = Sum.map (Option.map (Prod.map id f)) f (p s)

theorem Simulates.observe_eq {f : S → T} (h : Simulates p q f) (n : Nat) (s : S) :
    observe q n (f s) = observe p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe, observe, h s]
    rcases p s with (_|⟨a,v⟩)|v <;> simp [ih]

theorem Simulates.meaning_eq {f : S → T} (h : Simulates p q f) (s : S) :
    meaning q (f s) = meaning p s := by
  apply SetLike.ext
  intro x
  change (∃ n, x ≤ observe q n (f s)) ↔ ∃ n, x ≤ observe p n s
  simp only [h.observe_eq]

end Progress.Sequence
