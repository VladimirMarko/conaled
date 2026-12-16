import Applications.Incremental.SupportBalance

/-! A visible key in the exact summary of a fully covered subtree witnesses
a hit there, without specifying the first result.
Cache the first event separately if the query may accept it immediately. -/
namespace Incremental.Postings.Support
variable {K A : Type} [DecidableEq K]

def reuse (v : K → Bool) (w : Option K) (ks : List K) : Option K :=
  match w with
  | none => ks.find? v
  | some a => if a ∈ ks then some a else ks.find? v

def Seen (v : K → Bool) (w : Option K) := ∀ a ∈ w, v a

theorem reuse_seen {v : K → Bool} {w : Option K} (h : Seen v w) (ks : List K) :
    Seen v (reuse v w ks) := by
  have ok : Seen v (ks.find? v) := fun a ha => List.find?_some ha
  cases w
  · exact ok
  · rw [reuse]
    split
    · exact h
    · exact ok

theorem reuse_none {v : K → Bool} {w : Option K} (h : Seen v w) (ks : List K) :
    reuse v w ks = none ↔ ks.any v = false := by
  have g : ks.find? v = none ↔ ks.any v = false := by simp [List.find?_eq_none]
  cases w with
  | none => exact g
  | some a =>
    rw [reuse]
    split
    · rename_i ha
      have t := List.any_eq_true.mpr (show ∃ x ∈ ks, v x from ⟨a,ha,h a rfl⟩)
      simp [t]
    · exact g

def descend (v : K → Bool) (k n : Nat) (w : Option K) : Tree K → Option (Nat × K)
  | .empty => none
  | .leaf _ e =>
    if k ≤ n then
      if e = w then e.map (n,·) else (e.filter v).map (n,·)
    else none
  | .branch s l r =>
    if n+s.width ≤ k then none else
    let p := if k ≤ n then reuse v w s.keys else w
    if k ≤ n && p.isNone then none else
    descend v k n p l <|> descend v k (n+(info l).width) p r

theorem descend_eq {v : K → Bool} (k n : Nat) {w : Option K} (h : Seen v w) (t : Tree K) :
    descend v k n w t = seek v k n t := by
  induction t generalizing n w with
  | empty => rfl
  | leaf d e =>
    by_cases ew : e = w
    · subst e
      have f : w.filter v = w := by
        cases w with
        | none => rfl
        | some a => simp [h a rfl]
      simp [descend,seek,f]
    · simp [descend,seek,ew]
  | branch s l r il ir =>
    by_cases z : n+s.width ≤ k
    · simp [descend,seek,z]
    by_cases start : k ≤ n
    · have g := reuse_seen h s.keys
      simp [descend,seek,z,start,il _ g,ir _ g,reuse_none h]
    · simp [descend,seek,z,start,il _ h,ir _ h]

def initial (n : Nat) (t : Tree K) := seek (fun _ => true) 0 n t

def shortcut (v : K → Bool) (k : Nat) (first : Option (Nat × K))
    (fallback : Unit → Option (Nat × K)) : Option (Nat × K) :=
  match first with
  | none => none
  | some (i,a) => if k ≤ i && v a then some (i,a) else fallback ()

omit [DecidableEq K] in
theorem first_eq (v : K → Bool) (k n : Nat) (m : Format A K) (xs : List A) :
    shortcut v k (scan 0 (fun _ => true) m n xs) (fun _ => scan k v m n xs) =
      scan k v m n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases e : m.key x with
    | none => simpa only [scan,e,Option.filter_none] using ih (n + m.width x)
    | some a =>
      cases vis : v a <;> by_cases ok : k ≤ n <;> simp [scan,e,vis,ok,shortcut,Option.filter]

variable {u : KeyMerge K} {t : Tree K} {xs : List A} {m : Format A K}

theorem Overlay.Exact.descend (h : Overlay.Exact u m t xs) (v : K → Bool) (k n : Nat) :
    Support.descend v k n none t = scan k v m n xs :=
  (descend_eq k n (by simp [Seen]) t).trans (h.seek_eq v k n)

theorem Overlay.Exact.shortcut (h : Overlay.Exact u m t xs) (v : K → Bool) (k n : Nat) :
    Support.shortcut v k (initial n t) (fun _ => seek v k n t) = scan k v m n xs := by
  simp only [initial,h.seek_eq]
  exact first_eq v k n m xs

end Incremental.Postings.Support
