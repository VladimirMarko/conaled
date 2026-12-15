import Applications.Incremental.Postings

namespace Incremental.Postings
variable {A K : Type} [DecidableEq K] {m : Format A K}
  {n : Nat} {xs : List A} {t : Table K}

def positions (k : K) : Table K → List Nat
  | [] => []
  | b :: bs => if b.key = k then b.hits else positions k bs

theorem Exact.positions_eq (h : Exact m n xs t) (k : K) :
    positions k t = sites m k n xs := by
  have all (b : Bucket K) (g : b ∈ t) := (h b).mp g
  have mem (e : sites m k n xs ≠ []) : Bucket.mk k (sites m k n xs) ∈ t :=
    (h ⟨k,_⟩).mpr ⟨e,rfl⟩
  clear h
  induction t with
  | nil =>
    by_contra e
    exact List.not_mem_nil (mem (Ne.symm e))
  | cons a as ih =>
    rw [positions]
    split
    · rename_i e
      rw [← e]; exact (all _ List.mem_cons_self).2
    · rename_i e
      exact ih (fun x g => all x (List.mem_cons_of_mem _ g))
        fun g => (List.mem_cons.mp (mem g)).resolve_left fun p => e (congrArg Bucket.key p.symm)

def shift (old newPos : Nat) (is : List Nat) :=
  is.map fun i => newPos + (i-old)

theorem shift_sites (m : Format A K) (k : K) (old newPos base : Nat)
    (le : old ≤ base) (ys : List A) :
    shift old newPos (sites m k base ys) = sites m k (newPos + (base-old)) ys := by
  induction ys generalizing base with
  | nil => rfl
  | cons a as ih =>
    have eq := ih (base + m.width a) (by omega)
    rw [show newPos + (base + m.width a - old) = newPos + (base-old) + m.width a by omega] at eq
    simp only [sites]
    split
    · exact congrArg (List.cons _) eq
    · exact eq

def replace (lo hi stop : Nat) (mid prev : List Nat) :=
  prev.filter (· < lo) ++ mid ++ shift hi stop (prev.filter (hi ≤ ·))

theorem replace_sites (m : Format A K) (k : K) (n : Nat) (xs ys zs us : List A) :
    let lo := n + m.size xs
    replace lo (lo + m.size ys) (lo + m.size us) (sites m k lo us)
      (sites m k n (xs ++ (ys ++ zs))) = sites m k n (xs ++ (us ++ zs)) := by
  intro lo
  have left (i : Nat) (h : i ∈ sites m k n xs) : i < lo := (bounds m h).2
  have mid (i : Nat) (h : i ∈ sites m k lo ys) := bounds m h
  have right (i : Nat) (h : i ∈ sites m k (lo + m.size ys) zs) := (bounds m h).1
  simp only [replace,sites_append,List.filter_append]
  have eq := shift_sites m k (lo + m.size ys) (lo + m.size us) _ le_rfl zs
  simp only [Nat.sub_self,Nat.add_zero] at eq
  dsimp [lo] at *
  rw [List.filter_eq_self.mpr (by intro i h; exact decide_eq_true (left i h)),
      List.filter_eq_nil_iff.mpr (by intro i h; simp; exact (mid i h).1),
      List.filter_eq_nil_iff.mpr (by intro i h; have := right i h; simp; omega),
      List.filter_eq_nil_iff.mpr (by intro i h; have := left i h; simp; omega),
      List.filter_eq_nil_iff.mpr (by intro i h; have := mid i h; simp; omega),
      List.filter_eq_self.mpr (by intro i h; exact decide_eq_true (right i h))]
  simp only [List.nil_append,List.append_nil,eq,List.append_assoc]

/-- The old and new windows start at lo. Only the inserted rows and
the old index are read. -/
def repair (m : Format A K) (t : Table K) (lo hi : Nat) (us : List A) : Table K :=
  let keys := t.map Bucket.key ++ us.filterMap m.key
  let stop := lo + m.size us
  tabulate keys fun k => replace lo hi stop (sites m k lo us) (positions k t)

theorem Exact.repair {ys zs : List A} (h : Exact m n (xs ++ (ys ++ zs)) t) (us : List A) :
    let lo := n + m.size xs
    Exact m n (xs ++ (us ++ zs)) (Postings.repair m t lo (lo + m.size ys) us) := by
  intro lo b
  rw [Postings.repair,mem_tabulate,h.positions_eq,replace_sites]
  refine ⟨And.right,fun g => ⟨?_,g⟩⟩
  rw [List.mem_append,List.mem_map]
  by_cases e : sites m b.key lo us = []
  · left
    have old : sites m b.key n (xs ++ (ys ++ zs)) ≠ [] := by
      intro no
      apply g.1
      rw [g.2,sites_append,sites_append]
      simp only [sites_append,List.append_eq_nil_iff] at no
      have zero := shift_sites m b.key (lo + m.size ys) (lo + m.size us) _ le_rfl zs
      dsimp [lo] at *
      simp [no.2.2,shift] at zero
      simp [no.1,e,← zero]
    exact ⟨⟨b.key,_⟩,(h _).mpr ⟨old,rfl⟩,rfl⟩
  · exact .inr (occurs m e)

end Incremental.Postings
