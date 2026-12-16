import Examples.BranchingBody
import SquareKit.FiniteSaturation

/-! Reachable pairs of semantic functions with a shared syntax witness. -/
namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps SquareKit.FiniteGeneration.Frontier

set_option autoImplicit false
set_option warningAsError true

variable {I A B V X Y : Type} {k : Nat}

theorem fits_change (i : I) {t : Term I V} (h : Fits k t) : Fits k (change i t) := by
  rw [change,Fits.eq_def]
  exact fun _ => ⟨Nat.zero_le _,(rename _ t k).mpr h⟩

theorem fits_branch {l r : Term I V} (hl : Fits k l) (hr : Fits k r) :
    Fits k (branch l r) := by
  rw [branch,Fits.eq_def]
  intro i
  refine ⟨Nat.zero_le _,(rename _ _ k).mpr ?_⟩
  split <;> assumption

theorem fits_bind {t : Term I (Extended 1 V)} (h : Fits k t) : Fits (k+1) (bindOne t) := by
  rw [bindOne,Fits.eq_def]
  exact fun _ => ⟨Nat.succ_pos _,h⟩

abbrev Entry (I A B X Y V : Type) := Row A B X Y × Term I V

variable (a : Model I A) (b : Model I B) (e : Env A B X Y V)

def Valid (k : Nat) (r : Entry I A B X Y V) :=
  Fits k r.2 ∧ read a b e r.2 = r.1

def step (os : List I) (xs : List (Entry I A B X Y V)) :=
  xs.flatMap fun l =>
    (os.map fun i => (unary a b i l.1, change i l.2)) ++
    (xs.map fun r => (binary a b l.1 r.1, branch l.2 r.2))

theorem step_valid (os : List I) (k : Nat) (xs : List (Entry I A B X Y V))
    (h : ∀ x ∈ xs, Valid a b e k x) :
    ∀ x ∈ step a b os xs, Valid a b e k x := by
  intro x hx
  obtain ⟨l,hl,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨fl,el⟩ := h l hl
  rcases List.mem_append.mp mem with u | p
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact ⟨fits_change i fl, (read_change ..).trans (by rw [el])⟩
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp p
    obtain ⟨fr,er⟩ := h r hr
    exact ⟨fits_branch fl fr, (read_branch ..).trans (by rw [el,er])⟩

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps

set_option autoImplicit false
set_option warningAsError true

variable {I A B V W X Y : Type}
variable (a : Model I A) (b : Model I B) (e : Env A B X Y V)

structure Covers (k : Nat) (s : List (Row A B X Y)) : Prop where
  var : ∀ v, e v ∈ s
  change : ∀ i r, r ∈ s → unary a b i r ∈ s
  pair : ∀ l r, l ∈ s → r ∈ s → binary a b l r ∈ s
  bind : ∀ t : Term I (Extended 1 V), 1 ≤ k → Fits (k-1) t →
    observe a b (read a b (lift e) t) ∈ s

theorem complete {k : Nat} {s : List (Row A B X Y)} (c : Covers a b e k s)
    (t : Term I W) (h : Fits k t) (f : W → V) : read a b (e ∘ f) t ∈ s := by
  induction t with
  | var v => exact c.var (f v)
  | @app W op xs ih =>
    rw [Fits.eq_def] at h
    have eq : e ∘ (Sum.elim (Fin.elim0 : Fin 0 → V) f) = skip (e ∘ f) := by
      funext v
      cases v with
      | inl i => exact i.elim0
      | inr => rfl
    cases op with
    | change i =>
      have key := c.change i _ (ih (0 : Fin 1) (h (0 : Fin 1)).2 (Sum.elim Fin.elim0 f))
      change unary a b i (read a b (e ∘ (Sum.elim (Fin.elim0 : Fin 0 → V) f)) (xs (0 : Fin 1))) ∈ s at key
      erw [eq,read_skip] at key
      exact key
    | binary =>
      have key := c.pair _ _ (ih (0 : Fin 2) (h (0 : Fin 2)).2 (Sum.elim Fin.elim0 f))
        (ih (1 : Fin 2) (h (1 : Fin 2)).2 (Sum.elim Fin.elim0 f))
      change binary a b (read a b (e ∘ (Sum.elim (Fin.elim0 : Fin 0 → V) f)) (xs (0 : Fin 2)))
        (read a b (e ∘ (Sum.elim (Fin.elim0 : Fin 0 → V) f)) (xs (1 : Fin 2))) ∈ s at key
      erw [eq,read_skip,read_skip] at key
      exact key
    | inspect =>
      let g : Extended 1 W → Extended 1 V := Sum.map id f
      let t : Term I (Extended 1 W) := xs (0 : Fin 1)
      have key := c.bind (Expr.rename g t) (h (0 : Fin 1)).1 ((rename ..).mpr (h (0 : Fin 1)).2)
      rw [read_rename,show lift e ∘ g = lift (e ∘ f) by funext v; cases v <;> rfl,
        ← read_bind] at key
      exact key

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps SquareKit.FiniteGeneration.Frontier

set_option autoImplicit false
set_option warningAsError true

variable {I A B V X Y : Type}
variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

def capacity (A B X Y : Type) [Fintype A] [Fintype B] [Fintype X] [Fintype Y] :=
  Fintype.card A ^ Fintype.card X * Fintype.card B ^ Fintype.card Y + 1

variable (a : Model I A) (b : Model I B) (os : List I)

def finish (xs : List (Entry I A B X Y V)) :=
  saturate (step a b os) (capacity A B X Y) (fresh [] xs)

def projections (vs : List V) (e : Env A B X Y V) : List (Entry I A B X Y V) :=
  vs.map fun v => (e v, .var v)

/-- Recursively inspect the next context, then close the resulting seeds
and current variables under changes and ordered pairs. -/
def table : (k : Nat) → {V X Y : Type} → [Fintype X] → [Fintype Y] →
    [DecidableEq X] → [DecidableEq Y] → List V → Env A B X Y V → List (Entry I A B X Y V)
  | 0, _, _, _, _, _, _, _, vs, e => finish a b os (projections vs e)
  | k+1, _, _, _, _, _, _, _, vs, e =>
    finish a b os (projections vs e ++ (table k (.inl (0 : Fin 1) :: vs.map Sum.inr) (lift e)).map fun r =>
      (observe a b r.1, bindOne r.2))

theorem stable (xs : List (Entry I A B X Y V)) :
    keys xs ⊆ keys (finish a b os xs) ∧
    keys (step a b os (finish a b os xs)) ⊆ keys (finish a b os xs) := by
  have h := settled (step a b os) (capacity A B X Y) (fresh [] xs) (by
    simp only [Row, Fintype.card_prod, Fintype.card_fun, capacity]
    omega)
  refine ⟨?_,h.2⟩
  intro x hx
  apply List.map_subset _ h.1
  simpa only [List.nil_append, keys] using (covers [] xs x).mpr (by simpa only [List.nil_append, keys] using hx)

omit [DecidableEq X] [DecidableEq Y] in
theorem finish_valid (k : Nat) (e : Env A B X Y V) (xs : List (Entry I A B X Y V))
    (h : ∀ r ∈ xs, Valid a b e k r) :
    ∀ r ∈ finish a b os xs, Valid a b e k r :=
  saturate_ind _ _ (step_valid a b e os _) _ _ fun r hr => h r (retained _ _ hr)

theorem valid (k : Nat) (vs : List V) (e : Env A B X Y V) :
    ∀ r ∈ table a b os k vs e, Valid a b e k r := by
  have proj {V X Y} (e : Env A B X Y V) (vs : List V) (k : Nat) :
      ∀ r ∈ projections vs e, Valid a b e k r := by
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨by simp [Fits],rfl⟩
  induction k generalizing V X Y with
  | zero =>
    rw [table]
    exact finish_valid a b os _ e _ (proj e vs 0)
  | succ k ih =>
    rw [table]
    apply finish_valid
    intro r hr
    rcases List.mem_append.mp hr with hv | hb
    · exact proj e vs _ r hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    obtain ⟨ft,et⟩ := ih _ _ _ ht
    exact ⟨fits_bind ft,(read_bind ..).trans (by rw [et])⟩

theorem covers_finish (all : ∀ i, i ∈ os) (k : Nat) (e : Env A B X Y V)
    (xs : List (Entry I A B X Y V))
    (var : ∀ v, e v ∈ keys xs)
    (bind : ∀ t : Term I (Extended 1 V), 1 ≤ k → Fits (k-1) t →
      observe a b (read a b (lift e) t) ∈ keys xs) :
    Covers a b e k (keys (finish a b os xs)) := by
  obtain ⟨sub,close⟩ := stable a b os xs
  refine ⟨fun v => sub (var v),?_,?_,fun t p h => sub (bind t p h)⟩
  · intro i l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact close (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr
      ⟨x,hx,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,all i,rfl⟩))⟩,rfl⟩)
  · intro l r hl hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact close (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr
      ⟨x,hx,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,hy,rfl⟩))⟩,rfl⟩)

theorem contains (all : ∀ i, i ∈ os) (k : Nat) (vs : List V) (hv : ∀ v, v ∈ vs)
    (e : Env A B X Y V) (t : Term I V) (ht : Fits k t) :
    read a b e t ∈ keys (table a b os k vs e) := by
  have proj {V X Y} (e : Env A B X Y V) (vs : List V) (hv : ∀ v, v ∈ vs) (v : V) :
      e v ∈ keys (projections (I := I) vs e) :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv v,rfl⟩,rfl⟩
  induction k generalizing V X Y with
  | zero =>
    rw [table]
    exact complete a b e (covers_finish a b os all 0 e _ (proj e vs hv)
      (fun _ h => by omega)) t ht id
  | succ k ih =>
    rw [table]
    refine complete a b e (covers_finish a b os all (k+1) e _ ?_ ?_) t ht id
    · exact fun v => List.map_subset _ (List.subset_append_left _ _) (proj e vs hv v)
    · intro u _ hu
      have all' (v : Extended 1 V) : v ∈ Sum.inl (0 : Fin 1) :: vs.map Sum.inr := by
        cases v with
        | inl i => rw [Subsingleton.elim i 0]; exact List.mem_cons_self
        | inr w => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hv w,rfl⟩)
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp (ih _ all' (lift e) u hu)
      exact List.mem_map.mpr ⟨_,List.mem_append.mpr
        (.inr (List.mem_map.mpr ⟨x,hx,rfl⟩)),congrArg (observe a b) eq⟩

end Branching
