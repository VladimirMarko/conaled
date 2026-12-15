import Examples.StyleGroup

/-! Cache line-start diagnostics under each presence class of the single
name. The compiler and focused read still see the full binding. -/
namespace StyleRepair.TextEdit.Window.Diagnostic
open Incremental.Cursor Weight Linked

def events (bound : Bool) (l : Line) : List Problem :=
  match l.token with
  | .upper => [.oldSpelling]
  | .named => if bound then [] else [.unbound]
  | _ => []

def layout (bound : Bool) : Layout Line Problem := ⟨measure.width,events bound⟩

theorem events_eq (e : Binding) (l : Line) :
    events e.isSome l = Linked.Cursor.layout.events (Linked.build e l) := by
  obtain ⟨t,c⟩ := l
  cases t <;> cases e <;> rfl

theorem flat_eq (e : Binding) (ls : List Line) (n : Nat) :
    flat (layout e.isSome) n ls =
    flat Linked.Cursor.layout n (ls.map (Linked.build e)) := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,flat,flat,ih]
    simp only [layout,events_eq]
    rfl

theorem issues (d : Source) :
    (rebuild d.doc).issues = flat (layout d.scope.isSome) 2 d.rows := by
  rw [flat_eq,Linked.Cursor.flat_eq]
  simp [rebuild,render,Source.doc,diagnostics,Linked.build,compile,discover,program,
    view,List.map_map,Function.comp_def]
  rfl

theorem equivalent (a b : Binding) :
    (∀ ls k, first k (rebuild (Source.mk a ls).doc).issues =
      first k (rebuild (Source.mk b ls).doc).issues) ↔ a.isSome = b.isSome := by
  constructor
  · intro h
    specialize h [⟨.named,[]⟩] 2
    rw [issues,issues] at h
    cases a <;> cases b <;> first | rfl | contradiction
  · intro h ls k
    rw [issues,issues]
    simp only [h]

private def Starts (k : Nat) : List (Nat × Problem) → Prop
  | [] => True
  | (n,_) :: xs => k ≤ n ∧ Starts (n+1) xs

private theorem starts (ls : List Line) (n k : Nat) (le : k ≤ n) :
    Starts k (flat (layout false) n ls) := by
  induction ls generalizing k n with
  | nil => trivial
  | cons l ls ih =>
    have next : n + 1 ≤ n + measure.width l := by
      simp only [measure]
      omega
    have keep := ih _ _ (le.trans ((Nat.le_succ _).trans next))
    have after := ih _ _ next
    cases l with
    | mk t c =>
      cases t <;> first | exact keep | exact ⟨le,after⟩

private theorem recover {xs ys : List (Nat × Problem)} {k : Nat} (l : Starts k xs)
    (r : Starts k ys) (eq : ∀ i, k ≤ i → first i xs = first i ys) : xs = ys := by
  have head {k : Nat} (zs : List (Nat × Problem)) (h : Starts k zs) : first k zs = zs.head? := by
    cases zs with
    | nil => rfl
    | cons p ps =>
      obtain ⟨n,d⟩ := p
      simp [first,show k ≤ n from h.1]
  induction xs generalizing k ys with
  | nil =>
    have e := (eq k le_rfl).trans (head ys r)
    cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    have e := (head _ l).symm.trans ((eq k le_rfl).trans (head ys r))
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have same : x = y := Option.some.inj e
      subst y
      obtain ⟨n,d⟩ := x
      apply congrArg (List.cons (n,d))
      apply ih l.2 r.2
      intro i hi
      have h := eq i (l.1.trans (by omega))
      simpa [first,show ¬ i ≤ n by omega] using h

theorem filter_bound (ls : List Line) (n : Nat) :
    flat (layout true) n ls =
      (flat (layout false) n ls).filter fun p => p.2 == .oldSpelling := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih =>
    rw [flat,flat,ih,List.filter_append]
    obtain ⟨t,c⟩ := l
    cases t <;> rfl

/-- Exactly the information exposed by arbitrary cursor queries when
only the binding can change. This does not cover future body edits. -/
theorem future_iff (xs ys : List Line) :
    (∀ e k, first k (rebuild (Source.mk e xs).doc).issues =
      first k (rebuild (Source.mk e ys).doc).issues) ↔
      (rebuild (Source.mk none xs).doc).issues = (rebuild (Source.mk none ys).doc).issues := by
  simp only [issues,Option.isSome_none]
  constructor
  · exact fun h => recover (starts xs 2 2 le_rfl) (starts ys 2 2 le_rfl) (fun i _ => h none i)
  · intro h e k
    cases e with
    | none => exact congrArg (first k) h
    | some b =>
      simp only [Option.isSome_some,filter_bound,h]

structure Cache (bound : Bool) (f : File) where
  tree : Tree Line Problem
  balanced : Balanced (layout bound) tree
  rows : tree.items = f.body.rows

variable {b : Bool} {f : File}

theorem Cache.width (c : Cache b f) : c.tree.info.width = f.body.val.info.width := by
  rw [c.balanced.valid.correct.width,f.body.property.correct.width,c.rows]
  change extent (layout b) f.body.rows = extent measure f.body.rows
  generalize f.body.rows = ls
  induction ls with
  | nil => rfl
  | cons x xs ih => rw [extent,extent,ih]; rfl

structure Both (f : File) where
  absent : Cache false f
  present : Cache true f

/-- Count the root once. An absent result never descends. -/
def search {A : Type} (t : Tree A Problem) (k : Nat) : Tree.Search Problem :=
  if t.info.hits 2 k then t.seek 2 k else ⟨none,1⟩

theorem search_eq {A : Type} {m : Layout A Problem} {t : Tree A Problem}
    (h : Balanced m t) (k : Nat) :
    (search t k).answer = first k (flat m 2 t.items) ∧
    (search t k).visits ≤ rank t.info.count + 1 := by
  rw [search,h.valid.correct.hits]
  cases e : first k (flat m 2 t.items) with
  | none => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
  | some p => exact ⟨(h.valid.seek_eq 2 k).trans e,(Tree.visits_le ..).trans h.height_le⟩

def Both.query (t : Both f) (k : Nat) :=
  if f.scope.isSome then search t.present.tree k else search t.absent.tree k

theorem Both.correct (t : Both f) (k : Nat) :
    (t.query k).answer = first k (rebuild f.source.doc).issues ∧
    (t.query k).visits ≤ rank f.body.val.info.count + 1 := by
  have run {b : Bool} (c : Cache b f) :
      (search c.tree k).answer = first k (flat (layout b) 2 f.body.rows) ∧
      (search c.tree k).visits ≤ rank f.body.val.info.count + 1 := by
    have eq := search_eq c.balanced k
    rw [c.balanced.valid.correct.count,c.rows] at eq
    rw [f.body.property.correct.count]
    exact eq
  rw [issues]
  simp only [File.source,Both.query]
  cases h : f.scope.isSome
  · exact run t.absent
  · exact run t.present

end StyleRepair.TextEdit.Window.Diagnostic
