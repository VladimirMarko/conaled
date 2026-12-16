import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

/-! Ordered exploration of a finite unary orbit. Only the termination argument
uses a finite ambient enumeration. Word order goes from outermost to innermost. -/
namespace SquareKit.FiniteGeneration.Frontier
set_option autoImplicit false
set_option warningAsError true

variable {X I : Type} {P : Type*}
abbrev Row (I X : Type) := X × List I

def keys (rs : List (X × P)) := rs.map Prod.fst

def grow (alphabet : List I) (step : I → X → X) (rs : List (Row I X)) :=
  rs.flatMap fun r => alphabet.map fun i => (step i r.1, i :: r.2)

variable [DecidableEq X]

def fresh (seen : List X) : List (X × P) → List (X × P)
  | [] => []
  | r :: rs =>
    if r.1 ∈ seen then fresh seen rs
    else r :: fresh (r.1 :: seen) rs

theorem retained (xs : List X) (rs : List (X × P)) :
    fresh xs rs ⊆ rs := by
  induction rs generalizing xs with
  | nil => exact List.Subset.refl _
  | cons r rs ih =>
    rw [fresh]
    split
    · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (List.Subset.refl _))
    · exact List.cons_subset_cons _ (ih _)

theorem covers (xs : List X) (rs : List (X × P)) (x : X) :
    x ∈ xs ++ keys (fresh xs rs) ↔ x ∈ xs ++ keys rs := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    have old := ih xs
    have new := ih (r.1 :: xs)
    simp only [List.mem_append, List.mem_cons, keys] at *
    rw [fresh]
    split <;> simp only [List.map_cons, List.mem_cons] <;> grind

theorem unseen (xs : List X) (rs : List (X × P)) {r : X × P} (h : r ∈ fresh xs rs) :
    r.1 ∉ xs := by
  induction rs generalizing xs with
  | nil => simp [fresh] at h
  | cons t rs ih =>
    rw [fresh] at h
    split at h
    · exact ih xs h
    · rcases List.mem_cons.mp h with eq | mem
      · subst t; assumption
      · exact fun bad => ih _ mem (List.mem_cons_of_mem _ bad)

theorem unique (xs : List X) (rs : List (X × P)) :
    (keys (fresh xs rs)).Nodup := by
  induction rs generalizing xs with
  | nil => simp [fresh, keys]
  | cons t rs ih =>
    rw [fresh]
    split
    · exact ih _
    rw [keys, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro h
    obtain ⟨s,mem,eq⟩ := List.mem_map.mp h
    exact unseen _ _ mem (List.mem_cons.mpr (.inl eq))

end SquareKit.FiniteGeneration.Frontier

namespace SquareKit.FiniteGeneration.Frontier
set_option autoImplicit false
set_option warningAsError true

variable {I X : Type}
variable (step : I → X → X) (seed : X)

def read : List I → X
  | [] => seed
  | i :: w => step i (read w)

variable (ok : X → Bool)

/-- The candidate set is exactly the generated subalgebra. -/
def Exact (xs : List X) : Prop :=
  (∀ x, x ∈ xs ↔ ∃ w, read step seed w = x) ∧ ∀ x ∈ xs, ok x = true

def Shortest (w : List I) : Prop :=
  ok (read step seed w) = false ∧
    ∀ u : List I, u.length < w.length → ok (read step seed u) = true

def Correct : List X ⊕ List I → Prop
  | .inl xs => Exact step seed ok xs
  | .inr w => Shortest step seed ok w

structure Level (xs : List X) (rs : List (Row I X)) (d : Nat) : Prop where
  good : ∀ x ∈ xs, ok x = true
  short : ∀ w : List I, w.length < d → read step seed w ∈ xs
  prior : ∀ x ∈ xs, ∃ w, read step seed w = x
  sound : ∀ r ∈ rs, read step seed r.2 = r.1 ∧ r.2.length = d ∧ r.1 ∉ xs
  covers : ∀ w : List I, w.length ≤ d → read step seed w ∈ xs ++ keys rs
  closed : ∀ x ∈ xs, ∀ i, step i x ∈ xs ++ keys rs

variable {step seed ok} {xs : List X} {rs : List (Row I X)} {d : Nat}

theorem Level.done (h : Level step seed ok xs [] d) : Exact step seed ok xs := by
  refine ⟨fun x => ⟨h.prior x, ?_⟩, h.good⟩
  rintro ⟨w,rfl⟩
  induction w with
  | nil => simpa [keys] using h.covers [] (Nat.zero_le _)
  | cons i w ih => simpa [keys, read] using h.closed _ ih i

variable [DecidableEq X] (os : List I)

def next (step : I → X → X) (xs : List X) (rs : List (Row I X)) :=
  fresh (xs ++ keys rs) (grow os step rs)

theorem Level.move (all : ∀ i, i ∈ os) (h : Level step seed ok xs rs d)
    (pass : ∀ r ∈ rs, ok r.1 = true) :
    Level step seed ok (xs ++ keys rs) (next os step xs rs) (d+1) := by
  have close (x) (hx : x ∈ xs ++ keys rs) (i) :
      step i x ∈ (xs ++ keys rs) ++ keys (next os step xs rs) := by
    rw [next, SquareKit.FiniteGeneration.Frontier.covers]
    rcases List.mem_append.mp hx with old | new
    · exact List.mem_append_left _ (h.closed _ old i)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨i,all i,rfl⟩⟩,rfl⟩)
  refine ⟨?_,fun w hw => h.covers w (by omega),?_,?_,?_,close⟩
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · exact h.good _ old
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
    exact pass _ hr
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · exact h.prior _ old
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
    exact ⟨_,(h.sound r hr).1⟩
  · intro r hr
    have un := unseen _ _ hr
    obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp (retained _ _ hr)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨congrArg (step i) (h.sound t ht).1, congrArg Nat.succ (h.sound t ht).2.1, un⟩
  · rintro (_|⟨i,w⟩) hw
    · exact List.mem_append_left _ (h.covers [] (Nat.zero_le _))
    exact close _ (h.covers w (Nat.le_of_succ_le_succ hw)) i

/-- Work loop. Its fuel-zero branch returns only a candidate. Use `scan_ok`
with enough fuel to certify the outcome. Order by depth, then parent order,
then occurrence in the supplied alphabet. A new word shares its parent's tail. -/
def scan (step : I → X → X) (ok : X → Bool) :
    Nat → List X → List (Row I X) → List X ⊕ List I
  | 0, xs, _ => .inl xs
  | _ + 1, xs, [] => .inl xs
  | n + 1, xs, r :: tail =>
    let level := r :: tail
    match level.find? (fun t => !ok t.1) with
    | some t => .inr t.2
    | none => scan step ok n (xs ++ keys level) (next os step xs level)

theorem increase {r : Row I X} (h : Level step seed ok xs (r :: rs) d) :
    xs.toFinset.card < (xs ++ keys (r :: rs)).toFinset.card := by
  apply Finset.card_lt_card
  constructor
  · simp only [Finset.subset_iff, List.mem_toFinset, List.mem_append]
    exact fun _ hx => Or.inl hx
  · intro sub
    apply (h.sound _ List.mem_cons_self).2.2
    exact List.mem_toFinset.mp (sub (by simp [keys]))

theorem scan_ok [Fintype X] (all : ∀ i, i ∈ os) (n : Nat)
    (bound : Fintype.card X ≤ xs.toFinset.card + n) (h : Level step seed ok xs rs d) :
    Correct step seed ok (scan os step ok n xs rs) := by
  induction n generalizing xs rs d with
  | zero =>
    cases rs with
    | nil => exact h.done
    | cons r rs =>
      have lt := (increase h).trans_le (Finset.card_le_univ _)
      omega
  | succ n ih =>
    cases rs with
    | nil => exact h.done
    | cons r rs =>
      simp only [scan]
      split
      next t found =>
        have mem := List.mem_of_find?_eq_some found
        obtain ⟨eq,len,_⟩ := h.sound _ mem
        refine ⟨?_,fun u hu => h.good _ (h.short u (by omega))⟩
        rw [eq]
        simpa using List.find?_some found
      next e =>
        have inc := increase h
        exact ih (by omega) (h.move os all (by simpa using List.find?_eq_none.mp e))

omit [DecidableEq X] in
theorem initial (step : I → X → X) (seed : X) (ok : X → Bool) :
    Level step seed ok [] [(seed,[])] 0 := by
  constructor <;> simp [keys, read]

end SquareKit.FiniteGeneration.Frontier
