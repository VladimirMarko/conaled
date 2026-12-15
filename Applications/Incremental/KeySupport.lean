import Applications.Incremental.PostingQuery

/-! Shared relative positions. A branch stores the support of the
events below it, independent of which keys are currently visible. -/
namespace Incremental.Postings
variable {A K : Type}

theorem Format.size_append (m : Format A K) (xs ys : List A) :
    m.size (xs ++ ys) = m.size xs + m.size ys := by
  induction xs <;> simp [Format.size, *,Nat.add_assoc]

theorem scan_append (m : Format A K) (k n : Nat) (v : K → Bool) (xs ys : List A) :
    scan k v m n (xs ++ ys) =
      (scan k v m n xs <|> scan k v m (n + m.size xs) ys) := by
  induction xs generalizing n with
  | nil => simp [scan,Format.size]
  | cons x xs ih =>
    simp only [List.cons_append,scan,Format.size,ih,Nat.add_assoc]
    split <;> first | rfl | split <;> rfl

namespace Support

structure Summary (K : Type) where
  count : Nat
  width : Nat
  keys : List K

inductive Tree (K : Type) where
  | empty
  | leaf (width : Nat) (event : Option K)
  | branch (cache : Summary K) (left right : Tree K)

def info : Tree K → Summary K
  | .empty => ⟨0,0,[]⟩
  | .leaf w e => ⟨1,w,e.toList⟩
  | .branch s _ _ => s

variable [DecidableEq K]

def merge (a b : Summary K) : Summary K :=
  ⟨a.count + b.count, a.width + b.width,
   a.keys.filter (fun k => k ∉ b.keys) ++ b.keys⟩

def leaf (m : Format A K) (x : A) : Tree K := .leaf (m.width x) (m.key x)

inductive Valid (m : Format A K) : Tree K → List A → Prop where
  | empty : Valid m .empty []
  | leaf (x : A) : Valid m (Support.leaf m x) [x]
  | branch {l r xs ys} : Valid m l xs → Valid m r ys →
      Valid m (.branch (merge (info l) (info r)) l r) (xs ++ ys)

variable {m : Format A K} {t : Tree K} {xs : List A}

theorem Valid.count (h : Valid m t xs) : (info t).count = xs.length := by
  induction h with
  | empty | leaf => rfl
  | branch hl hr il ir => rw [info,merge,List.length_append]; simp only [il,ir]

theorem Valid.width (h : Valid m t xs) : (info t).width = m.size xs := by
  induction h with
  | empty => rfl
  | leaf => simp [Support.leaf,info,Format.size]
  | branch hl hr il ir => rw [info,merge,Format.size_append]; simp only [il,ir]

theorem Valid.mem (h : Valid m t xs) (a : K) :
    a ∈ (info t).keys ↔ ∃ x ∈ xs, m.key x = some a := by
  induction h with
  | empty => simp [info]
  | leaf => simp [Support.leaf,info]
  | branch hl hr il ir =>
    rw [info,merge]; simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    simp only [il,ir]; grind

def seek (v : K → Bool) (k n : Nat) : Tree K → Option (Nat × K)
  | .empty => none
  | .leaf _ e => if k ≤ n then (e.filter v).map (n,·) else none
  | .branch s l r =>
    if n + s.width ≤ k || (k ≤ n && !(s.keys.any v)) then none
    else seek v k n l <|> seek v k (n + (info l).width) r

omit [DecidableEq K] in
private theorem hit {v : K → Bool} {k n : Nat} {p : Nat × K}
    (h : scan k v m n xs = some p) :
    k < n + m.size xs ∧ ∃ x ∈ xs, m.key x = some p.2 ∧ v p.2 := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    rw [scan] at h
    have later (g : scan k v m (n + m.width x) xs = some p) :
        k < n + m.size (x :: xs) ∧ ∃ y ∈ x :: xs, m.key y = some p.2 ∧ v p.2 := by
      obtain ⟨lt,y,hy,e⟩ := ih g
      exact ⟨by rw [Format.size,← Nat.add_assoc]; exact lt,y,List.mem_cons_of_mem _ hy,e⟩
    split at h
    · rename_i a e
      split at h
      · cases h
        exact ⟨by rw [Format.size,Format.width]; omega,x,List.mem_cons_self,
          Option.filter_eq_some_iff.mp e⟩
      · exact later h
    · exact later h

theorem Valid.seek_eq (h : Valid m t xs) (v : K → Bool) (k n : Nat) :
    seek v k n t = scan k v m n xs := by
  induction h generalizing n with
  | empty => rfl
  | leaf x =>
    simp only [Support.leaf,seek,scan]
    cases (m.key x).filter v <;> split <;> rfl
  | branch hl hr il ir =>
    rw [seek]
    split
    · rename_i skip
      have ok := Valid.branch hl hr
      cases e : scan k v m n _ with
      | none => rfl
      | some p =>
        obtain ⟨lt,x,hx,hkey,hv⟩ := hit e
        rw [← ok.width] at lt
        have any := List.any_eq_true.mpr ⟨p.2,(ok.mem _).mpr ⟨x,hx,hkey⟩,hv⟩
        rw [info] at lt any
        simp [any,Nat.not_le.mpr lt] at skip
    · rw [scan_append,il,ir,hl.width]

end Support
end Incremental.Postings
