import Applications.Incremental.GapEdit

namespace Incremental.Postings.Gaps
variable {A K : Type}

abbrev Directory (K : Type) := List (K × Block)

def decode (n : Nat) (t : Directory K) : Table K :=
  t.map fun a => ⟨a.1,a.2.hits n⟩

def query (n k : Nat) (v : K → Bool) : Directory K → Option (Nat × K)
  | [] => none
  | (a,b) :: as =>
    let here := if v a then (b.seek n k).map (·,a) else none
    earlier here (query n k v as)

theorem query_eq (t : Directory K) (n k : Nat) (v : K → Bool) :
    query n k v t = Postings.query k v (decode n t) := by
  induction t with
  | nil => rfl
  | cons a as ih =>
    simp only [decode,List.map_cons,Postings.query,pick] at *
    rw [query,Block.seek_eq,ih]

variable [DecidableEq K]

def collect (ks : List K) (f : K → Block) : Directory K :=
  ks.eraseDups.filterMap fun a =>
    let b := f a
    if b.tree.info.count = 0 then none else some (a,b)

private theorem missing (b : Block) (n : Nat) : b.tree.info.count = 0 ↔ b.hits n = [] := by
  rw [b.balanced.valid.correct.count,Block.hits]
  cases b.tree.items with
  | nil => simp [starts,sites]
  | cons => simp [starts_cons]

theorem decode_collect (ks : List K) (f : K → Block) (n : Nat) :
    decode n (collect ks f) = tabulate ks fun a => (f a).hits n := by
  unfold decode collect tabulate
  induction ks.eraseDups with
  | nil => rfl
  | cons a as ih =>
    rw [List.filterMap_cons,List.filterMap_cons]
    dsimp only
    cases e : (f a).hits n with
    | nil => rw [ite_eq_left ((missing _ _).mpr e)]; exact ih
    | cons x xs =>
      have ne := (missing (f a) n).not.mpr (by rw [e]; simp)
      rw [ite_eq_right ne]; simp only [List.map_cons,ih,e]

structure Valid (m : Format A K) (n : Nat) (xs : List A) (t : Directory K) : Prop where
  exact_rows : Exact m n xs (decode n t)
  width : ∀ p ∈ t, p.2.width = m.size xs

variable {m : Format A K} {n : Nat} {xs ys zs : List A} {t : Directory K}

theorem Valid.query_eq (h : Valid m n xs t) (k : Nat) (v : K → Bool) :
    query n k v t = scan k v m n xs := by
  rw [Gaps.query_eq,h.exact_rows.query_eq]

private theorem widths {ks : List K} {f : K → Block} {w : Nat}
    (h : ∀ k, (f k).width = w) : ∀ p ∈ collect ks f, p.2.width = w := by
  intro p hp
  obtain ⟨a,_,e⟩ := List.mem_filterMap.mp hp
  dsimp only at e
  split at e
  · contradiction
  · cases Option.some.inj e; exact h a

def build (m : Format A K) (xs : List A) :=
  collect (xs.filterMap m.key) fun a => prepend m a xs (blank 0)

theorem valid_build (m : Format A K) (n : Nat) (xs : List A) :
    Valid m n xs (build m xs) := by
  unfold build
  constructor
  · rw [decode_collect]
    have eq (a : K) : (prepend m a xs (blank 0)).hits n = sites m a n xs :=
      (prepend_eq m a xs (blank 0) n).2.trans (List.append_nil _)
    simp only [eq]
    exact exact_build m n xs
  · exact widths fun a => (prepend_eq m a xs (blank 0) n).1

def find (a : K) (w : Nat) : Directory K → Block
  | [] => blank w
  | (k,b) :: bs => if k = a then b else find a w bs

theorem find_eq (a : K) (w n : Nat) (t : Directory K) :
    (find a w t).hits n = positions a (decode n t) := by
  induction t with
  | nil => rfl
  | cons p ps ih =>
    simp only [decode,List.map_cons,positions] at *
    rw [find]; split <;> simp_all

theorem Valid.find_width (h : Valid m n xs t) (a : K) :
    (find a (m.size xs) t).width = m.size xs := by
  have all := h.width
  clear h
  induction t with
  | nil => rfl
  | cons p ps ih =>
    rw [find]; split
    · exact all p List.mem_cons_self
    · exact ih fun x hx => all x (List.mem_cons_of_mem _ hx)

def repair (m : Format A K) (t : Directory K) (w lo hi : Nat) (us : List A) :=
  collect (t.map Prod.fst ++ us.filterMap m.key)
    fun a => edit m a (find a w t) lo hi us

theorem Valid.repair (h : Valid m n (xs ++ (ys ++ zs)) t) (us : List A) :
    Valid m n (xs ++ (us ++ zs))
      (Gaps.repair m t (m.size (xs ++ (ys ++ zs))) (m.size xs) (m.size xs + m.size ys) us) := by
  let w := m.size (xs ++ (ys ++ zs))
  have eq (a : K) := edit_eq m a (find a w t) (m.size xs) (m.size xs + m.size ys) us
    (by rw [h.find_width];simp [Format.size_append])
    (by rw [h.find_width];simp [Format.size_append]) n
  unfold Gaps.repair
  constructor
  · rw [decode_collect]
    have ex := h.exact_rows.repair us
    dsimp only [Postings.repair] at ex
    rw [show (decode n t).map Bucket.key = t.map Prod.fst by simp [decode,Function.comp_def]] at ex
    convert ex using 2
    funext a
    rw [(eq a).2,find_eq,← Nat.add_assoc]
  · apply widths
    intro a
    rw [(eq a).1,h.find_width]
    simp [Format.size_append,← Nat.add_assoc]

end Incremental.Postings.Gaps
