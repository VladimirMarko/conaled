import Mathlib.Data.Finset.Max
import Examples.ForcedPairs

/-! Completion for pairs that must be described by equality of two labels.
A missing fourth corner can force a pair that no program delivers. -/
namespace SquareKit.FiniteTheory.Translation.Completion

variable {n m : Nat}

def Rectangular (s : Set (Cell n m)) : Prop :=
  ∀ x u y v, (x,y) ∈ s → (u,y) ∈ s → (u,v) ∈ s → (x,v) ∈ s

def Labels (s : Set (Cell n m)) : Prop :=
  ∃ (f : View n) (g : View m), ∀ x y, (x,y) ∈ s ↔ f x = g y

def fiber (s : Finset (Cell n m)) (x : Value n) :=
  Finset.univ.filter fun y => (x,y) ∈ s

def cofiber (s : Finset (Cell n m)) (y : Value m) :=
  Finset.univ.filter fun v => ∃ x : Value n, (x,y) ∈ s ∧ (x,v) ∈ s

theorem fiber_iff (s : Finset (Cell n m)) (x : Value n) (y : Value m) :
    y ∈ fiber s x ↔ (x,y) ∈ s := by simp [fiber]

theorem cofiber_iff (s : Finset (Cell n m)) (v y : Value m) :
    v ∈ cofiber s y ↔ ∃ x : Value n, (x,y) ∈ s ∧ (x,v) ∈ s := by simp [cofiber]

theorem fiber_eq (s : Finset (Cell n m)) (h : Rectangular (s : Set (Cell n m))) (x : Value n) (y : Value m)
    (e : (x,y) ∈ s) : fiber s x = cofiber s y := by
  ext v
  rw [fiber_iff,cofiber_iff]
  constructor
  · exact fun k => ⟨x,e,k⟩
  · rintro ⟨a,b,c⟩
    exact h x a y v e b c

def labelOf (t : Finset (Value m)) (fallback : Nat) :=
  if h : t.Nonempty then (t.min' h).val else fallback

def leftLabels (s : Finset (Cell n m)) : View n :=
  fun x => labelOf (fiber s x) (m+1)

def rightLabels (s : Finset (Cell n m)) : View m :=
  fun y => labelOf (cofiber s y) (m+2)

theorem label_eq (s : Finset (Cell n m)) (h : Rectangular (s : Set (Cell n m)))
    (x : Value n) (y : Value m) : (x,y) ∈ s ↔ leftLabels s x = rightLabels s y := by
  unfold leftLabels rightLabels
  constructor
  · intro a
    have k : (cofiber s y).Nonempty := ⟨y,(cofiber_iff s y y).mpr ⟨x,a,a⟩⟩
    rw [fiber_eq s h x y a]
    simp only [labelOf,dite_eq_left k]
  · unfold labelOf
    split <;> split <;> intro a
    · rename_i b c
      have e := Fin.ext a
      have hx := (fiber_iff ..).mp (Finset.min'_mem _ b)
      rw [e] at hx
      obtain ⟨u,hy,hz⟩ := (cofiber_iff ..).mp (Finset.min'_mem _ c)
      exact h x u _ y hx hz hy
    all_goals omega

theorem Labels.rectangular {s : Set (Cell n m)} : Labels s → Rectangular s := by
  rintro ⟨f,g,k⟩ x u y v a b c
  exact (k x v).mpr (((k x y).mp a).trans (((k u y).mp b).symm.trans ((k u v).mp c)))

theorem labels_iff (s : Finset (Cell n m)) :
    Labels (s : Set (Cell n m)) ↔ Rectangular (s : Set (Cell n m)) := by
  constructor
  · exact Labels.rectangular
  · exact fun h => ⟨leftLabels s,rightLabels s,label_eq s h⟩

variable {σ : Vocabulary} (l : Destination σ n) (r : Destination σ m)

abbrev extendedWidth : Option (Letter σ) → Nat
  | .none => 3
  | .some p => width p

def corner (v : Fin 3 → Cell n m) : Cell n m :=
  if (v 0).2 = (v 1).2 ∧ (v 1).1 = (v 2).1 then ((v 0).1,(v 2).2) else v 0

def extended : (p : Option (Letter σ)) → (Fin (extendedWidth p) → Cell n m) → Cell n m
  | .none, v => corner v
  | .some p, v => applyBoth l r p v

theorem closed_labels (s : Set (Cell n m)) :
    FiniteGeneration.Closed (extended l r) s ↔
      Destination.Local (asLink s) l r ∧ Rectangular s := by
  rw [← closed_iff]
  constructor
  · intro h
    refine ⟨fun p => h (some p),?_⟩
    intro x u y v a b c
    let t : Fin 3 → Cell n m := fun i =>
      if i.val = 0 then (x,y) else if i.val = 1 then (u,y) else (u,v)
    have k : ∀ i, t i ∈ s := by
      intro i
      unfold t
      split
      · exact a
      · split
        · exact b
        · exact c
    have e := h none t k
    change corner t ∈ s at e
    rw [corner,ite_eq_left (by exact ⟨rfl,rfl⟩)] at e
    exact e
  · rintro ⟨a,b⟩ (_|p) v hv
    · change corner v ∈ s
      unfold corner
      split
      · rename_i e
        apply b (v 0).1 (v 1).1 (v 0).2 (v 2).2 (hv 0)
        · rw [e.1]
          exact hv 1
        · rw [e.2]
          exact hv 2
      · exact hv 0
    · exact a p v hv

def labeled (s : Finset (Cell n m)) := FiniteGeneration.generate (extended l r) s

theorem labeled_spec (s : Finset (Cell n m)) :
    Destination.Local (asLink (labeled l r s)) l r ∧
    Labels (labeled l r s : Set (Cell n m)) :=
  ⟨((closed_labels l r _).mp (FiniteGeneration.closed _ s)).1,
    (labels_iff _).mpr ((closed_labels l r _).mp (FiniteGeneration.closed _ s)).2⟩

theorem least_labeled (s : Finset (Cell n m)) (t : Set (Cell n m))
    (k : CompatibleSet l r t) (e : Labels t) :
    (labeled l r s : Set (Cell n m)) ⊆ t ↔ (s : Set (Cell n m)) ⊆ t := by
  apply FiniteGeneration.least
  apply (closed_labels l r t).mpr
  exact ⟨(closed_iff l r t).mp ((compatible_iff l r t).mp k),e.rectangular⟩

theorem labeled_compatible (s : Finset (Cell n m)) :
    CompatibleSet l r (labeled l r s) :=
  (compatible_iff l r _).mpr ((closed_iff l r _).mpr (labeled_spec l r s).1)

theorem same_completion (s : Finset (Cell n m)) :
    forced l r s = labeled l r s ↔ Rectangular (forced l r s : Set (Cell n m)) := by
  constructor
  · intro h
    rw [h]
    exact (labeled_spec l r s).2.rectangular
  · intro h
    apply Finset.Subset.antisymm
    · exact fun _ hx => (least_forced l r s _ (labeled_compatible l r s)).mpr
        (fun _ e => FiniteGeneration.subset_generate _ s e) hx
    · exact fun _ hx => (least_labeled l r s _ (forced_compatible l r s)
        ((labels_iff _).mpr h)).mpr (fun _ e => FiniteGeneration.subset_generate _ s e) hx

inductive Presentation where
  | arbitrary
  | byLabels

def propose (s : Finset (Cell n m)) : Presentation → Finset (Cell n m)
  | .arbitrary => forced l r s
  | .byLabels => labeled l r s

def Accepts (kind : Presentation) (t : Set (Cell n m)) : Prop :=
  CompatibleSet l r t ∧ (kind = .byLabels → Labels t)

/-- An author may allow additional pairs but prohibit others. The proposed
relation is only a solution if every pair respects that upper bound. -/
theorem feasible (s allowed : Finset (Cell n m)) (kind : Presentation) :
    propose l r s kind ⊆ allowed ↔
      ∃ t : Set (Cell n m), Accepts l r kind t ∧ (s : Set (Cell n m)) ⊆ t ∧
        t ⊆ (allowed : Set (Cell n m)) := by
  constructor
  · intro h
    refine ⟨propose l r s kind,?_,?_,fun _ hx => h hx⟩
    · cases kind with
      | arbitrary => exact ⟨forced_compatible l r s,by simp⟩
      | byLabels => exact ⟨labeled_compatible l r s,fun _ => (labeled_spec l r s).2⟩
    · cases kind <;> exact fun _ e => FiniteGeneration.subset_generate _ s e
  · rintro ⟨t,⟨k,e⟩,hs,ht⟩
    cases kind with
    | arbitrary => exact fun _ hx => ht ((least_forced l r s t k).mpr hs hx)
    | byLabels => exact fun _ hx => ht ((least_labeled l r s t k (e rfl)).mpr hs hx)

end SquareKit.FiniteTheory.Translation.Completion
