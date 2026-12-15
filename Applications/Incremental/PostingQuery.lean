import Applications.Incremental.PostingEdit

namespace Incremental.Postings
variable {A K : Type}

def earlier : Option (Nat × K) → Option (Nat × K) → Option (Nat × K)
  | none, y => y
  | x, none => x
  | some x, some y => if x.1 ≤ y.1 then some x else some y

def pick (k : Nat) (enabled : K → Bool) (b : Bucket K) :=
  if enabled b.key then ((b.hits.find? (k ≤ ·)).map fun i => (i,b.key)) else none

def query (k : Nat) (enabled : K → Bool) : Table K → Option (Nat × K)
  | [] => none
  | b :: bs => earlier (pick k enabled b) (query k enabled bs)

private structure Least (P : Nat → K → Prop) (r : Option (Nat × K)) : Prop where
  sound : ∀ i a, r = some (i,a) → P i a
  least : ∀ i a, P i a → ∃ j b, r = some (j,b) ∧ j ≤ i

private theorem Least.left {P : Nat → K → Prop} {r s : Option (Nat × K)}
    (h : Least P r) {i : Nat} {a : K} (p : P i a) :
    ∃ j b, earlier r s = some (j,b) ∧ j ≤ i := by
  obtain ⟨j,b,e,le⟩ := h.least i a p
  subst r
  cases s with
  | none => exact ⟨_,_,rfl,le⟩
  | some y => rw [earlier]; split <;> exact ⟨_,_,rfl,by omega⟩

private theorem Least.right {P : Nat → K → Prop} {r s : Option (Nat × K)}
    (h : Least P s) {i : Nat} {a : K} (p : P i a) :
    ∃ j b, earlier r s = some (j,b) ∧ j ≤ i := by
  obtain ⟨j,b,e,le⟩ := h.least i a p
  subst s
  cases r with
  | none => exact ⟨_,_,rfl,le⟩
  | some y => rw [earlier]; split <;> exact ⟨_,_,rfl,by omega⟩

variable [DecidableEq K] {m : Format A K} {n : Nat} {xs : List A} {t : Table K}
  (k : Nat) (enabled : K → Bool)

private def Live (b : Bucket K) (i : Nat) (a : K) :=
  b.key = a ∧ enabled a ∧ k ≤ i ∧ i ∈ b.hits

private theorem pick_least (a : K) (m : Format A K) (xs : List A) (n : Nat) :
    let b := Bucket.mk a (sites m a n xs)
    Least (Live k enabled b) (pick k enabled b) := by
  induction xs generalizing n with
  | nil => constructor <;> simp [Live,pick,sites]
  | cons x xs ih =>
    specialize ih (n + m.width x)
    simp only [sites]
    split
    · by_cases ok : enabled a ∧ k ≤ n
      · simp only [pick,ok.1,ite_true,List.find?_cons,decide_eq_true ok.2,Option.map_some]
        refine ⟨?_,?_⟩
        · rintro i b e
          cases e
          exact ⟨rfl,ok.1,ok.2,List.mem_cons_self⟩
        · rintro i b ⟨rfl,_,_,hit⟩
          refine ⟨_,_,rfl,?_⟩
          rcases List.mem_cons.mp hit with e|h
          · exact e.ge
          · exact (Nat.le_add_right ..).trans (bounds m h).1
      · have eq : pick k enabled ⟨a,n :: sites m a (n + m.width x) xs⟩ =
            pick k enabled ⟨a,sites m a (n + m.width x) xs⟩ := by
          by_cases e : enabled a
          · simp [pick,e,show ¬ k ≤ n from fun p => ok ⟨e,p⟩]
          · simp [pick,e]
        rw [eq]
        refine ⟨?_,?_⟩
        · intro i b h
          obtain ⟨e,v,l,g⟩ := ih.sound i b h
          exact ⟨e,v,l,List.mem_cons_of_mem _ g⟩
        · rintro i b ⟨rfl,v,l,g⟩
          exact ih.least i _ ⟨rfl,v,l,(List.mem_cons.mp g).resolve_left fun e => ok ⟨v,e ▸ l⟩⟩
    · exact ih

private theorem selected (all : ∀ b ∈ t, b.hits = sites m b.key n xs) :
    Least (fun i a => ∃ b ∈ t, Live k enabled b i a) (query k enabled t) := by
  induction t with
  | nil => constructor <;> simp [query]
  | cons b bs ih =>
    specialize ih (fun a e => all a (List.mem_cons_of_mem _ e))
    have p : Least (Live k enabled b) (pick k enabled b) := by
      have e : b = ⟨b.key,sites m b.key n xs⟩ := by rw [← all b List.mem_cons_self]
      exact e.symm ▸ pick_least k enabled b.key m xs n
    rw [query]
    constructor
    · intro i a h
      have e : pick k enabled b = some (i,a) ∨ query k enabled bs = some (i,a) := by
        unfold earlier at h
        split at h <;> first | exact .inl h | exact .inr h | split at h <;> simp_all
      rcases e with l|r
      · exact ⟨_,List.mem_cons_self,p.sound i a l⟩
      · obtain ⟨c,g,z⟩ := ih.sound i a r
        exact ⟨c,List.mem_cons_of_mem _ g,z⟩
    · rintro i a ⟨c,g,z⟩
      rcases List.mem_cons.mp g with rfl|g
      · exact p.left z
      · exact ih.right (a := a) (i := i) ⟨_,g,z⟩

private def Eligible (m : Format A K) (n : Nat) (xs : List A) (i : Nat) (a : K) :=
  enabled a ∧ k ≤ i ∧ i ∈ sites m a n xs

private theorem Exact.least (h : Exact m n xs t) :
    Least (Eligible k enabled m n xs) (query k enabled t) := by
  have p := selected k enabled (fun b e => ((h b).mp e).2)
  constructor
  · intro i a e
    obtain ⟨b,g,rfl,v,l,z⟩ := p.sound i a e
    exact ⟨v,l,((h b).mp g).2 ▸ z⟩
  · rintro i a ⟨v,l,z⟩
    exact p.least i a ⟨⟨a,_⟩,(h _).mpr ⟨List.ne_nil_of_mem z,rfl⟩,rfl,v,l,z⟩

def scan (m : Format A K) (n : Nat) : List A → Option (Nat × K)
  | [] => none
  | x :: xs =>
    match (m.key x).filter enabled with
    | some a => if k ≤ n then some (n,a) else scan m (n + m.width x) xs
    | none => scan m (n + m.width x) xs

private theorem scan_eq {r : Option (Nat × K)} (p : Least (Eligible k enabled m n xs) r) :
    r = scan k enabled m n xs := by
  induction xs generalizing n with
  | nil =>
    rw [scan]
    cases r with
    | none => rfl
    | some y => exact False.elim (List.not_mem_nil (p.sound _ _ rfl).2.2)
  | cons x xs ih =>
    by_cases e : ∃ a, m.key x = some a ∧ enabled a ∧ k ≤ n
    · obtain ⟨a,key,v,l⟩ := e
      obtain ⟨j,b,g,le⟩ := p.least n a ⟨v,l,by simp [sites,key]⟩
      have z := (p.sound j b g).2.2
      have no : j ∉ sites m b (n + m.width x) xs := by
        intro h
        have := (bounds m h).1
        unfold Format.width at this
        omega
      rw [sites] at z
      split at z
      · rename_i hit
        have eq := (List.mem_cons.mp z).resolve_right no
        have same := Option.some.inj (key.symm.trans hit)
        subst b j
        simp [scan,key,Option.filter,v,l,g]
      · exact False.elim (no z)
    · have no : scan k enabled m n (x :: xs) = scan k enabled m (n + m.width x) xs := by
        rw [scan]
        split
        · rename_i a hit
          have key := Option.filter_eq_some_iff.mp hit
          have lt : ¬ k ≤ n := fun l => e ⟨a,key.1,key.2,l⟩
          simp [lt]
        · rfl
      rw [no]
      apply ih
      constructor
      · intro i a g
        obtain ⟨v,l,z⟩ := p.sound i a g
        refine ⟨v,l,?_⟩
        rw [sites] at z
        split at z
        · rename_i key
          exact (List.mem_cons.mp z).resolve_left fun eq => e ⟨a,key,v,eq ▸ l⟩
        · exact z
      · rintro i a ⟨v,l,z⟩
        exact p.least i a ⟨v,l,by rw [sites]; split <;> simp [z]⟩

theorem Exact.query_eq (h : Exact m n xs t) :
    query k enabled t = scan k enabled m n xs := scan_eq k enabled (h.least k enabled)

/-- One past the greatest start. Zero represents no event. -/
def reach : List Nat → Nat
  | [] => 0
  | i :: is => max (i+1) (reach is)

def summary (t : Table K) := t.map fun b => (b.key,reach b.hits)

def possible (s : List (K × Nat)) :=
  s.any fun p => enabled p.1 && decide (k < p.2)

omit [DecidableEq K] in
theorem impossible (no : possible k enabled (summary t) = false) :
    query k enabled t = none := by
  have empty (is : List Nat) (le : reach is ≤ k) : is.find? (k ≤ ·) = none := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [reach,max_le_iff] at le
      simp [show ¬ k ≤ i by omega,ih le.2]
  induction t with
  | nil => rfl
  | cons b bs ih =>
    have e : (enabled b.key && decide (k < reach b.hits)) = false ∧
        possible k enabled (summary bs) = false := Bool.or_eq_false_iff.mp no
    rw [query,ih e.2,pick]
    by_cases v : enabled b.key
    · have le : reach b.hits ≤ k := by simpa [v] using e.1
      simp [v,empty b.hits le,earlier]
    · simp [v,earlier]

theorem Exact.possible_eq (h : Exact m n xs t) :
    (if possible k enabled (summary t) then scan k enabled m n xs else none) =
      scan k enabled m n xs := by
  cases e : possible k enabled (summary t) with
  | true => rfl
  | false => exact (impossible k enabled e).symm.trans (h.query_eq k enabled)

end Incremental.Postings
