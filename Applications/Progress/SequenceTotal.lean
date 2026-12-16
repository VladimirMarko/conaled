import Applications.Progress.Sequence

/-! A silent transition is unobservable at the level of spines. A clocked
client can still distinguish one pull from two. -/

set_option autoImplicit false
set_option warningAsError true

namespace Progress.Sequence
open SquareKit PartialSpine SpineObservations
universe u
variable {S T A : Type u}

theorem after_yield {p : Step S A} {s t : S} {a : A} {k : Nat}
    (h : Evaluates p s (some (a,t)) k) (n : Nat) :
    0 < k ∧ observe p (k+n) s = cons a (observe p n t) := by
  generalize e : some (a,t) = v at h
  induction h with
  | done eq =>
    cases e
    rw [Nat.one_add, observe, eq]
    exact ⟨by decide, rfl⟩
  | next eq _ ih =>
    rw [Nat.succ_add, observe, eq]
    exact ⟨Nat.zero_lt_succ _, (ih e).2⟩

def embed (p : Producer S A) : Step S A := fun s => (p s).map some id

theorem embed_evaluates {p : Producer S A} {s : S} {v : A × S} {k : Nat}
    (h : Evaluates p s v k) : Evaluates (embed p) s (some v) k := by
  induction h with
  | done eq => exact .done (by simp [embed, eq])
  | next eq _ ih => exact .next (by simp [embed, eq]) ih

theorem delivered {p : Producer S A} {s t : S} {xs : List A} {k : Nat}
    (h : Delivers p s xs t k) : observe (embed p) k s = openPrefix xs := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [(after_yield (embed_evaluates e) _).2, ih, openPrefix_cons]

theorem embed_square (p : Producer S A) (s : S) :
    meaning (embed p) s = observations p s := by
  apply SetLike.ext
  intro q
  constructor
  · rintro ⟨n,h⟩
    suffices observe (embed p) n s ∈ observations p s from (observations p s).lower h this
    clear h
    induction n generalizing s with
    | zero => exact ⟨[], s, 0, .nil s, le_rfl⟩
    | succ n ih =>
      rw [observe]
      cases e : p s with
      | inl v =>
        rcases v with ⟨a,t⟩
        obtain ⟨xs, u, k, d, l⟩ := ih t
        refine ⟨a :: xs, u, 1+k, .cons (.done e) d, ?_⟩
        simp only [embed, e, Sum.map_inl, openPrefix_cons]
        exact Below.cons a l
      | inr t =>
        obtain ⟨xs, u, k, d, l⟩ := ih t
        cases xs with
        | nil => exact ⟨[],s,0,.nil s,by simpa [embed,e] using l⟩
        | cons a xs => exact ⟨a::xs,u,k+1,d.prepend_silent e,by simpa [embed,e] using l⟩
  · rintro ⟨xs,t,k,h,l⟩
    exact ⟨k, (delivered h).symm ▸ l⟩

theorem total (p : Step S A) (c : Coalgebra T A) (state : T → S)
    (next : ∀ t, ∃ k, Evaluates p (state t) (some ((c t).1,state (c t).2)) k)
    (t : T) : meaning p (state t) = stream (Stream'.corec' c t) := by
  have stage (n : Nat) (v : T) :
      ∃ k ≥ n, observe p k (state v) = openPrefix ((Stream'.corec' c v).take n) := by
    rw [← unfold_eq_take_corec]
    induction n generalizing v with
    | zero => exact ⟨0,le_rfl,rfl⟩
    | succ n ih =>
      obtain ⟨k,h⟩ := next v
      obtain ⟨l,b,e⟩ := ih (c v).2
      obtain ⟨pos,eq⟩ := after_yield h l
      exact ⟨k+l,by omega,by rw [eq,e,unfold,openPrefix_cons]⟩
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,b,e⟩ := stage n t
    exact ⟨n,le_trans h ((observe_mono p _ b).trans_eq e)⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,_,e⟩ := stage n t
    exact ⟨k, le_trans h (le_of_eq e.symm)⟩

/-- Restrict the carrier to states with evidence for the next yield. The
unfolding is unique even if a client presents its own solution. -/
theorem unfolds (p : Step S A) (inv : S → Prop)
    (next : ∀ s, inv s → ∃ a t k, Evaluates p s (some (a,t)) k ∧ inv t) :
    ∃ c : Coalgebra (Subtype inv) A,
      (∀ t, meaning p t.val = stream (Stream'.corec' c t)) ∧
      ∀ f : Subtype inv → Stream' A,
        (∀ t, f t = Stream'.cons (c t).1 (f (c t).2)) → f = Stream'.corec' c := by
  choose a t k h using next
  let c : Coalgebra (Subtype inv) A := fun s => (a _ s.property, ⟨t _ s.property,(h _ s.property).2⟩)
  refine ⟨c, total p c Subtype.val (fun v => ⟨k _ v.property,(h _ v.property).1⟩), ?_⟩
  intro f law
  funext v
  apply Stream'.take_theorem
  intro n
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [law v, Stream'.corec'_eq, Stream'.take_succ_cons, Stream'.take_succ_cons, ih]

end Progress.Sequence
