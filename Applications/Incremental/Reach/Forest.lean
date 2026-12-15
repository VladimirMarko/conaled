import Applications.Incremental.Reach.History

/-! Maintain a rooted discovery order. On a cut, keep exactly its surviving paths. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}

structure Forest (n : Nat) where
  seen : Marks n
  parent : Store n (Option (Vertex n))
  links : List (Vertex n × Vertex n)

def singleton (s : Vertex n) : Forest n :=
  ⟨flag (clear n) s,Vector.replicate n none,[]⟩

def Forest.attach (f : Forest n) (i j : Vertex n) : Forest n :=
  ⟨flag f.seen j,write f.parent j (some i),(i,j)::f.links⟩

inductive Rooted (s : Vertex n) (e : Edges n) : Forest n → Prop
  | root : Rooted s e (singleton s)
  | attach {f : Forest n} {i j : Vertex n} (prev : Rooted s e f)
      (p : i ∈ marked f.seen) (fresh : j ∉ marked f.seen) (edge : e i j) :
      Rooted s e (f.attach i j)

variable {s : Vertex n} {e : Edges n} {f : Forest n}

theorem Rooted.sound (h : Rooted s e f) : marked f.seen ≤ paths s e := by
  intro j hj
  induction h generalizing j with
  | root =>
    simp [singleton,mem_flag,marked_clear] at hj
    exact hj.symm ▸ (ReflTransGen.refl : paths s e s)
  | attach _ p _ edge ih =>
    rcases (mem_flag _ _ _).mp hj with rfl|old
    · exact ReflTransGen.tail (ih p) edge
    · exact ih old

theorem Rooted.parent_seen (h : Rooted s e f) {i j : Vertex n}
    (hp : lookup f.parent j = some i) : j ∈ marked f.seen := by
  induction h with
  | root => simp [singleton,lookup] at hp
  | @attach t a b _ _ _ _ ih =>
    by_cases same : b = j
    · exact (mem_flag _ _ _).mpr (.inl same.symm)
    · exact (mem_flag _ _ _).mpr (.inr (ih (by simpa [Forest.attach,lookup_write,same] using hp)))

theorem Rooted.transport (h : Rooted s e f) {u : Edges n}
    (keep : ∀ i j, lookup f.parent j = some i → e i j → u i j) :
    Rooted s u f := by
  induction h with
  | root => exact .root
  | @attach t a b prev p fresh ed ih =>
    refine .attach (ih ?_) p fresh (keep _ _ ?_ ed)
    · intro i j hp
      by_cases same : b = j
      · subst j
        exact False.elim (fresh (prev.parent_seen hp))
      · exact keep i j (by simpa [Forest.attach,lookup_write,same] using hp)
    · simp [Forest.attach,lookup_write]

theorem Rooted.bypass (h : Rooted s e f) (a : Edit n)
    (out : lookup f.parent a.dst ≠ some a.src) :
    Rooted s (revise e a) f := by
  apply h.transport
  intro i j hp old
  unfold revise
  split
  · grind
  · exact old

def prune (s : Vertex n) (a : Edit n) : List (Vertex n × Vertex n) → Forest n
  | [] => singleton s
  | (i,j)::xs =>
    let f := prune s a xs
    if lookup f.seen i && !(i == a.src && j == a.dst) then f.attach i j else f

theorem Rooted.prune_spec (h : Rooted s e f) (a : Edit n) :
    Rooted s (revise e a) (prune s a f.links) ∧
    marked (prune s a f.links).seen ≤ marked f.seen := by
  induction h with
  | root => exact ⟨.root,le_rfl⟩
  | @attach t i j _ _ fresh ed ih =>
    simp only [Forest.attach,prune]
    split
    · rename_i guard
      simp at guard
      refine ⟨.attach ih.1 guard.1 (fun h => fresh (ih.2 h)) ?_,?_⟩
      · simp [revise,ed]; grind
      · intro k hk
        exact (mem_flag _ _ _).mpr (((mem_flag _ _ _).mp hk).imp_right (fun h => ih.2 h))
    · exact ⟨ih.1, fun _ hk => (mem_flag _ _ _).mpr (.inr (ih.2 hk))⟩

def chosen (xs : List (Vertex n × Vertex n)) : Edges n := fun i j => (i,j) ∈ xs

theorem Rooted.targets (h : Rooted s e f) {i j : Vertex n}
    (mem : chosen f.links i j) : j ∈ marked f.seen := by
  induction h with
  | root => simp [chosen,singleton] at mem
  | attach _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with eq|old
    · exact (mem_flag _ _ _).mpr (.inl (congrArg Prod.snd eq))
    · exact (mem_flag _ _ _).mpr (.inr (ih old))

theorem Rooted.sources (h : Rooted s e f) {i j : Vertex n}
    (mem : chosen f.links i j) : i ∈ marked f.seen := by
  induction h with
  | root => simp [chosen,singleton] at mem
  | attach _ p _ _ ih =>
    apply (mem_flag _ _ _).mpr
    right
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact p
    · exact ih old

theorem Rooted.depth (h : Rooted s e f) :
    ∃ rank : Vertex n → Nat, (∀ i ∈ marked f.seen, rank i ≤ f.links.length) ∧
      ∀ i j, chosen f.links i j → rank i < rank j := by
  induction h with
  | root => exact ⟨fun _ => 0,by simp,by simp [singleton,chosen]⟩
  | @attach t u v prev p fresh _ ih =>
    obtain ⟨rank,bound,lt⟩ := ih
    refine ⟨Function.update rank v (t.links.length+1),?_,?_⟩
    · intro j hj
      rcases (mem_flag _ _ _).mp hj with eq|old
      · simp [eq,Forest.attach]
      · have ne : j ≠ v := fun eq => fresh (eq ▸ old)
        simp [Function.update_of_ne ne,Forest.attach]
        exact (bound _ old).trans (Nat.le_succ _)
    · intro i j edge
      rcases List.mem_cons.mp edge with eq|prior
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have ne : i ≠ j := fun e => fresh (e ▸ p)
        rw [Function.update_self,Function.update_of_ne ne]
        exact Nat.lt_succ_of_le (bound _ p)
      · have ne : i ≠ v := fun eq => fresh (eq ▸ prev.sources prior)
        have other : j ≠ v := fun eq => fresh (eq ▸ prev.targets prior)
        rw [Function.update_of_ne ne,Function.update_of_ne other]
        exact lt _ _ prior

theorem Rooted.wellFounded (h : Rooted s e f) : WellFounded (chosen f.links) := by
  obtain ⟨rank,_,lt⟩ := h.depth
  exact Subrelation.wf (fun h => lt _ _ h) (measure rank).wf

theorem Rooted.prune_closed (h : Rooted s e f) (a : Edit n) (del : a.present = false) :
    step s (revise (chosen f.links) a) (marked (prune s a f.links).seen) ≤
      marked (prune s a f.links).seen := by
  induction h with
  | root =>
    rintro v (rfl|⟨i,_,ed⟩)
    · simp [prune,singleton,mem_flag]
    · simp [revise,chosen,singleton,del] at ed
  | @attach t u v prev _ fresh _ ih =>
    let r := prune s a t.links
    have survive : marked r.seen ≤ marked (prune s a (t.attach u v).links).seen := by
      simp only [Forest.attach,prune]
      split
      · exact fun _ h => (mem_flag _ _ _).mpr (.inr h)
      · exact le_rfl
    rintro j (rfl|⟨i,hi,ed⟩)
    · exact survive (ih (.inl rfl))
    · have old : i ∈ marked r.seen := by
        simp only [Forest.attach,prune] at hi
        split at hi
        · rcases (mem_flag _ _ _).mp hi with eq|p
          · subst i
            unfold revise at ed
            split at ed
            · simp [del] at ed
            · rcases List.mem_cons.mp ed with eq|link
              · have eq' : v = u := congrArg Prod.fst eq
                grind
              · exact False.elim (fresh (prev.sources link))
          · exact p
        · exact hi
      unfold revise at ed
      split at ed
      · simp [del] at ed
      · rename_i ok
        rcases List.mem_cons.mp ed with eq|link
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          have guard : lookup (prune s a t.links).seen i = true := old
          simp [Forest.attach,prune,guard,mem_flag,show i ≠ a.src ∨ j ≠ a.dst by grind]
        · exact survive (ih (.inr ⟨i,old,by simpa [revise,ok,chosen] using link⟩))

theorem Rooted.lift (h : Rooted s e f) {u : Edges n}
    (hsub : chosen f.links ≤ u) : Rooted s u f := by
  induction h with
  | root => exact .root
  | @attach t i j _ p fresh _ ih =>
    exact .attach (ih fun a b link => hsub a b (List.mem_cons_of_mem _ link))
      p fresh (hsub i j List.mem_cons_self)

theorem Rooted.prune_eq (h : Rooted s e f) (a : Edit n) (del : a.present = false) :
    marked (prune s a f.links).seen = paths s (revise (chosen f.links) a) :=
  le_antisymm ((h.lift le_rfl).prune_spec a).1.sound (paths_le (h.prune_closed a del))

theorem Rooted.root_mem (h : Rooted s e f) : s ∈ marked f.seen := by
  induction h with
  | root => simp [singleton,mem_flag]
  | attach _ _ _ _ ih => exact (mem_flag _ _ _).mpr (.inr ih)
end Incremental.Reach
