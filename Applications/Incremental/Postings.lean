import Applications.Incremental.Cursor

/-! One optional event key per positive-width record. Store the ordered
start positions separately for each key that occurs. -/
namespace Incremental.Postings
variable {A K : Type}

structure Format (A K : Type) where
  payload : A → Nat
  key : A → Option K

def Format.width (m : Format A K) (a : A) := m.payload a + 1

def Format.size (m : Format A K) : List A → Nat
  | [] => 0
  | a :: as => m.width a + m.size as

variable (m : Format A K) [DecidableEq K]

def sites (k : K) (n : Nat) : List A → List Nat
  | [] => []
  | a :: as =>
    let rest := sites k (n + m.width a) as
    if m.key a = some k then n :: rest else rest

theorem sites_append (k : K) (n : Nat) (xs ys : List A) :
    sites m k n (xs ++ ys) = sites m k n xs ++ sites m k (n + m.size xs) ys := by
  induction xs generalizing n with
  | nil => simp [sites,Format.size]
  | cons a as ih =>
    simp only [List.cons_append,sites,Format.size,ih,Nat.add_assoc]
    split <;> rfl

theorem bounds {k : K} {n i : Nat} {xs : List A} (h : i ∈ sites m k n xs) :
    n ≤ i ∧ i < n + m.size xs := by
  induction xs generalizing n with
  | nil => contradiction
  | cons a as ih =>
    simp only [sites] at h
    rw [Format.size,Format.width]
    split at h
    · rcases List.mem_cons.mp h with e|h
      · omega
      · have := ih h
        unfold Format.width at this
        omega
    · have := ih h
      unfold Format.width at this
      omega

structure Bucket (K : Type) where
  key : K
  hits : List Nat
  deriving DecidableEq, Repr

abbrev Table (K : Type) := List (Bucket K)

def tabulate (ks : List K) (f : K → List Nat) : Table K :=
  ks.eraseDups.filterMap fun k =>
    match f k with
    | [] => none
    | n :: ns => some ⟨k,n :: ns⟩

def Exact (n : Nat) (xs : List A) (t : Table K) :=
  ∀ b, b ∈ t ↔ b.hits ≠ [] ∧ b.hits = sites m b.key n xs

theorem mem_tabulate (ks : List K) (f : K → List Nat) (b : Bucket K) :
    b ∈ tabulate ks f ↔ b.key ∈ ks ∧ b.hits ≠ [] ∧ b.hits = f b.key := by
  simp only [tabulate,List.mem_filterMap,List.mem_eraseDups]
  constructor
  · rintro ⟨k,h,e⟩
    split at e
    · contradiction
    · rename_i x xs eq
      cases Option.some.inj e
      exact ⟨h,List.cons_ne_nil _ _,eq.symm⟩
  · rintro ⟨h,ne,e⟩
    refine ⟨_,h,?_⟩
    rw [← e]
    cases b with
    | mk k xs => cases xs <;> first | rfl | contradiction

theorem occurs {n : Nat} {xs : List A} {k : K} (h : sites m k n xs ≠ []) :
    k ∈ xs.filterMap m.key := by
  induction xs generalizing n with
  | nil => exact False.elim (h rfl)
  | cons a as ih =>
    simp only [sites] at h
    split at h
    · rename_i eq
      exact List.mem_filterMap.mpr ⟨_,List.mem_cons_self,eq⟩
    · obtain ⟨b,r,e⟩ := List.mem_filterMap.mp (ih h)
      exact List.mem_filterMap.mpr ⟨b,List.mem_cons_of_mem _ r,e⟩

def build (n : Nat) (xs : List A) : Table K :=
  tabulate (xs.filterMap m.key) fun k => sites m k n xs

theorem exact_build (n : Nat) (xs : List A) : Exact m n xs (build m n xs) := by
  intro b
  rw [build,mem_tabulate]
  exact ⟨And.right,fun h => ⟨occurs m (h.2 ▸ h.1),h⟩⟩

end Incremental.Postings
