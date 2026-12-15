import SquareKit.DependentTheoryMaps.Occurrences
import Mathlib.Logic.Function.Basic

/-! A path witnesses a single free leaf, even when renaming merges its label
with that of a sibling. The local Fin slots cannot be selected from outside. -/
namespace SquareKit.DependentTheoryMaps

inductive Site (S : Signature) : {V : Type} → Expr S V → V → Type 1 where
  | here {V : Type} (x : V) : Site S (.var x) x
  | child {V : Type} {s : S.Symbol} {xs : (i : Fin (S.arity s)) →
      Expr S (Fin (S.binds s i) ⊕ V)} {x : V} (i : Fin (S.arity s))
      (p : Site S (xs i) (.inr x)) : Site S (.app s xs) x

namespace Site
variable {S : Signature} {V W : Type} {t : Expr S V} {x : V}

def edit : {V : Type} → {t : Expr S V} → {x : V} → Site S t x → V → Expr S V
  | _, _, _, .here _, y => .var y
  | _, .app s xs, _, .child i p, y => .app s (Function.update xs i (edit p (.inr y)))

def rename : {W V : Type} → {t : Expr S V} → {x : V} → Site S t x →
    (f : V → W) → Site S (Expr.rename f t) (f x)
  | _, _, _, _, .here x, f => .here (f x)
  | _, _, _, _, .child i p, f => .child i (rename p (Sum.map id f))

theorem restore (p : Site S t x) : p.edit x = t := by
  induction p with
  | here => rfl
  | child i p ih => simp [edit, ih]

theorem natural (p : Site S t x) (f : V → W) (y : V) :
    (p.rename f).edit (f y) = Expr.rename f (p.edit y) := by
  induction p generalizing W with
  | here => rfl
  | child i p ih =>
    simp only [rename, edit, Expr.rename]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact ih (Sum.map id f) (.inr y)
    · simp only [Function.update_of_ne h]

theorem sibling {s : S.Symbol} {xs : (i : Fin (S.arity s)) → Expr S (Fin (S.binds s i) ⊕ V)}
    {i j : Fin (S.arity s)} (p : Site S (xs i) (.inr x)) (h : j ≠ i) (y : V) :
    ∃ ys, (child (xs := xs) i p).edit y = .app s ys ∧ ys j = xs j :=
  ⟨_, rfl, Function.update_of_ne h _ _⟩

open Positions

private theorem split_once {I X Y : Type} (i : I) (l : List I) (hn : l.Nodup)
    (hi : i ∈ l) (f : Y → I → List X) (g : I → List X)
    (h : ∀ y j, j ≠ i → f y j = g j) :
    ∃ a b, ∀ y, l.flatMap (f y) = a ++ f y i ++ b := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hnj, hn⟩ := List.nodup_cons.mp hn
    by_cases e : j = i
    · subst j
      refine ⟨[], l.flatMap g, fun y => ?_⟩
      have he : l.flatMap (f y) = l.flatMap g := by
        apply List.flatMap_congr
        intro k hk
        exact h y k (by rintro rfl; contradiction)
      simp [he]
    · obtain ⟨a,b,hab⟩ := ih hn ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
      exact ⟨g j ++ a, b, fun y => by simp [hab, h y j e]⟩

theorem collect_edit {R X : Type} (p : Site S t x) (a : Labels S R) (r : R)
    (f : V → R → List X) :
    ∃ l b u, ∀ y, collect a f r (p.edit y) = l ++ f y b ++ u := by
  induction p generalizing r with
  | here => exact ⟨[], r, [], fun _ => by simp [edit, collect]⟩
  | @child V s xs x i p ih =>
    obtain ⟨l,b,u,h⟩ := ih (a s i) (under f)
    obtain ⟨l',u',h'⟩ := split_once i _ (List.nodup_finRange _) (List.mem_finRange i)
      (fun y : V => fun j => collect a (under f) (a s j)
        (Function.update xs i (p.edit (.inr y)) j))
      (fun j => collect a (under f) (a s j) (xs j))
      (fun _ _ ne => by rw [Function.update_of_ne ne])
    refine ⟨l' ++ l, b, u ++ u', fun y => ?_⟩
    simp only [edit, collect]
    rw [h' y, Function.update_self, h]
    simp [under]

/-- Prefix, inherited label and suffix are fixed before choosing a new variable. -/
theorem uses_edit {R : Type} (p : Site S t x) (a : Labels S R) (r : R) :
    ∃ l b u, uses a r t = l ++ (x,b) :: u ∧
      ∀ y, uses a r (p.edit y) = l ++ (y,b) :: u := by
  obtain ⟨l,b,u,h⟩ := p.collect_edit a r (fun v k => [(v,k)])
  exact ⟨l,b,u,by simpa [uses, restore] using h x, fun y => by simpa [uses] using h y⟩

private structure Block {I X : Type} (f : I → List X) (is : List I) (l : List X) (x : X) (u : List X) where
  ps : List I
  i : I
  qs : List I
  a : List X
  b : List X
  children : is = ps ++ i :: qs
  selected : f i = a ++ x :: b
  before : l = ps.flatMap f ++ a
  after : u = b ++ qs.flatMap f

private def block {I X : Type} (f : I → List X) (is : List I) (l : List X) (x : X) (u : List X)
    (h : is.flatMap f = l ++ x :: u) : Block f is l x u := by
  cases is with
  | nil => simp at h
  | cons j js =>
    rw [List.flatMap_cons] at h
    by_cases e : l.length < (f j).length
    · have split : f j = l ++ x :: (f j).drop (l.length + 1) ∧
          u = (f j).drop (l.length + 1) ++ js.flatMap f := by
        rcases List.append_eq_append_iff.mp h with ⟨a,ha,_⟩ | ⟨b,hj,hb⟩
        · simp [ha] at e; omega
        rcases List.cons_eq_append_iff.mp hb with ⟨rfl,_⟩ | ⟨c,rfl,hu⟩
        · simp [hj] at e
        simp [hj,hu,List.drop_append]
      exact ⟨[],j,js,l,_,rfl,split.1,rfl,split.2⟩
    · have split : l = f j ++ l.drop (f j).length ∧
          js.flatMap f = l.drop (f j).length ++ x :: u := by
        rcases List.append_eq_append_iff.mp h with ⟨a,ha,h'⟩ | ⟨b,hj,hb⟩
        · simp [ha,h']
        rcases List.cons_eq_append_iff.mp hb with ⟨rfl,h'⟩ | ⟨c,rfl,_⟩
        · simp [hj,h']
        simp [hj] at e
      obtain ⟨ps,i,qs,c,b,he,hf,ha,hu⟩ := block f js _ x u split.2
      exact ⟨j :: ps,i,qs,c,b,by simp [he],hf,by rw [List.flatMap_cons,List.append_assoc,← ha,← split.1],hu⟩

/-- The observations strictly before a path, independent of any replacement. -/
def prefixUses {R X : Type} (a : Labels S R) :
    {V : Type} → {t : Expr S V} → {x : V} → Site S t x → R → (V → R → List X) → List X
  | _, _, _, .here _, _, _ => []
  | _, .app s xs, _, .child i p, _, f =>
    ((List.finRange (S.arity s)).takeWhile (· != i)).flatMap
      (fun j => collect a (under f) (a s j) (xs j)) ++ prefixUses a p (a s i) (under f)

private def selectCollect {V R : Type} (a : Labels S R) (x : W) (b : R)
    (t : Expr S V) (r : R) (lift : W → V) (f : V → R → List (W × R))
    (leaf : ∀ v k l u, f v k = l ++ (x,b) :: u →
      v = lift x ∧ l = [] ∧ ∀ y, f (lift y) k = l ++ (y,b) :: u)
    (l u : List (W × R)) (h : collect a f r t = l ++ (x,b) :: u) :
    {p : Site S t (lift x) // prefixUses a p r f = l ∧ ∀ y, collect a f r (p.edit (lift y)) = l ++ (y,b) :: u} := by
  match t with
  | .var v =>
    obtain ⟨e,hl,hy⟩ := leaf v r l u h
    subst v
    exact ⟨.here _,hl.symm,hy⟩
  | .app s xs =>
    let g := fun i => collect a (under f) (a s i) (xs i)
    obtain ⟨ps,i,qs,c,d,he,hi,hl,hu⟩ :=
      block g (List.finRange (S.arity s)) l (x,b) u h
    have hn := List.nodup_finRange (S.arity s)
    rw [he] at hn
    have skip (j) (hj : j ∈ ps ∨ j ∈ qs) : j ≠ i := by
      rintro rfl
      simp only [List.nodup_append, List.nodup_cons] at hn
      exact hj.elim (fun hm => hn.2.2 j hm j (by simp) rfl) hn.2.1.1
    obtain ⟨p,pre,hp⟩ := selectCollect a x b (xs i) (a s i) (Sum.inr ∘ lift) (under f) (by
      rintro (v|v) k l' u' e
      · simp [under] at e
      · obtain ⟨hv,hy⟩ := leaf v k l' u' e
        exact ⟨congrArg Sum.inr hv,hy⟩) c d hi
    refine ⟨.child i p, ?_, fun y => ?_⟩
    · rw [prefixUses, pre, he, List.takeWhile_append_of_pos
        (fun j hj => by simp [skip j (.inl hj)])]
      simpa [List.takeWhile] using hl.symm
    let g' := fun j => collect a (under f) (a s j)
      (Function.update xs i (p.edit (.inr (lift y))) j)
    have same (js : List _) (hj : ∀ j ∈ js, j ∈ ps ∨ j ∈ qs) :
        js.flatMap g' = js.flatMap g := by
      apply List.flatMap_congr
      intro j hm
      simp [g',g,Function.update_of_ne (skip j (hj j hm))]
    have hit : g' i = c ++ (y,b) :: d := by
      unfold g'
      rw [Function.update_self]
      exact hp y
    change (List.finRange (S.arity s)).flatMap g' = _
    rw [he, List.flatMap_append, List.flatMap_cons, hit,
      same ps (fun _ => Or.inl), same qs (fun _ => Or.inr), hl, hu]
    simp

/-- Choose the split first, even among repetitions of the same labelled use. -/
def select {R : Type} (a : Labels S R) (r b : R) (l u : List (V × R))
    (h : uses a r t = l ++ (x,b) :: u) :
    {p : Site S t x // prefixUses a p r (fun v k => [(v,k)]) = l ∧ ∀ y, uses a r (p.edit y) = l ++ (y,b) :: u} := by
  refine selectCollect a x b t r id (fun v k => [(v,k)]) ?_ l u h
  intro v k l' u' e
  cases l' <;> simp at e
  rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
  simp

theorem locate {R : Type} (a : Labels S R) (r b : R) (l u : List (V × R))
    (h : uses a r t = l ++ (x,b) :: u) :
    ∃ p : Site S t x, ∀ y, uses a r (p.edit y) = l ++ (y,b) :: u :=
  let p := select a r b l u h
  ⟨p.val, p.property.2⟩

/-- Even if V has just one inhabitant, the selected address can be observed
by tagging it with a fresh value after weakening into Option V. -/
theorem mark {R : Type} (a : Labels S R) (r b : R) (l u : List (V × R))
    (h : uses a r t = l ++ (x,b) :: u) :
    ∃ p : Site S (Expr.rename some t) (some x),
      uses a r (p.edit none) =
        l.map (Prod.map some id) ++ (none,b) :: u.map (Prod.map some id) := by
  have e : uses a r (Expr.rename some t) =
      l.map (Prod.map some id) ++ (some x,b) :: u.map (Prod.map some id) := by
    unfold uses
    rw [Positions.rename, collect_eq, h]
    have mapOne (xs : List (V × R)) :
        (xs.map (fun p => [(some p.1, p.2)])).flatten = xs.map (fun p => (some p.1, p.2)) := by
      induction xs <;> simp_all only [List.map_cons, List.flatten_cons, List.singleton_append,
        List.map_nil, List.flatten_nil]
    simp [List.flatMap_def, Prod.map_def, mapOne]
  obtain ⟨p,hp⟩ := locate a r b _ _ e
  exact ⟨p,hp none⟩

open Occurrences
variable {R X : Type} {b : R}

def chooseSlot (a : Labels S R) (r : R) (j : Slot (x,b) (uses a r t)) :
    let q := (split (x,b) _ j).val
    {p : Site S t x // prefixUses a p r (fun v k => [(v,k)]) = q.1 ∧
      ∀ y, uses a r (p.edit y) = q.1 ++ (y,b) :: q.2} :=
  select a r b _ _ (split (x,b) _ j).property

/-- A zero-based position among free uses. Hidden slots consume no positions. -/
def lookup (a : Labels S R) (r : R) (t : Expr S V) (n : Nat) :
    Option (Σ v : V, Site S t v) :=
  if h : n < (uses a r t).length then
    let i := (⟨n,h⟩ : Fin (uses a r t).length)
    some ⟨_, (chooseSlot a r (indexed _ i).val).val⟩
  else none

theorem lookup_none (a : Labels S R) (r : R) (t : Expr S V) (n : Nat) :
    lookup a r t n = none ↔ (uses a r t).length ≤ n := by
  unfold lookup
  split <;> simp_all

theorem lookup_exact (a : Labels S R) (r : R) (t : Expr S V) (n : Nat)
    (v : V) (p : Site S t v) (h : lookup a r t n = some ⟨v,p⟩) :
    let l := prefixUses a p r (fun w k => [(w,k)])
    l.length = n ∧ ∃ b u, ∀ y, uses a r (p.edit y) = l ++ (y,b) :: u := by
  unfold lookup at h
  split at h
  · rename_i hn
    cases h
    let i : Fin (uses a r t).length := ⟨n,hn⟩
    obtain ⟨e,edits⟩ := (chooseSlot (t := t) a r (indexed _ i).val).property
    refine ⟨(congrArg List.length e).trans (indexed _ i).property, ?_⟩
    exact ⟨_,_,fun y => (edits y).trans (congrArg (fun l => l ++ _) e.symm)⟩
  · contradiction

theorem prefixUses_rename (p : Site S t x) (a : Labels S R) (r : R)
    (g : V → W) (f : W → R → List X) :
    prefixUses a (p.rename g) r f = prefixUses a p r (f ∘ g) := by
  induction p generalizing W r with
  | here => rfl
  | @child V s xs x i p ih =>
    have lift (j : Fin (S.arity s)) :
        under f ∘ Sum.map (id : Fin (S.binds s j) → _) g = under (f ∘ g) := by
      funext y
      cases y <;> rfl
    simp only [rename, prefixUses, Positions.rename, lift]
    apply congrArg (List.append _)
    rw [← lift i]
    exact ih _ _ _

/-- Keep each destination as a labelled slot so it may be selected again. -/
def descendants (a : Labels S R) (r : R) (σ : V → Expr S W)
    (j : Slot (x,b) (uses a r t)) :
    List (Σ z : W × R, Slot z (uses a r (Expr.subst σ t))) :=
  let f := fun p : V × R => uses a p.2 (σ p.1)
  let ys := f (x,b)
  (List.finRange ys.length).map fun i =>
    let z := ys.get i
    ⟨z, (substitution a r t σ z).symm (inject f (x,b) z _ j (indexed ys i).val)⟩

theorem descendants_length (a : Labels S R) (r : R) (σ : V → Expr S W)
    (j : Slot (x,b) (uses a r t)) :
    (descendants a r σ j).length = (uses a b (σ x)).length := by
  simp [descendants]

/-- All replacements occur in order, including equal observations. -/
theorem descendants_ranks (a : Labels S R) (r : R) (σ : V → Expr S W)
    (j : Slot (x,b) (uses a r t)) :
    (descendants a r σ j).map (fun z =>
      ranks (fun p : V × R => uses a p.2 (σ p.1)) z.1 (uses a r t)
        ((substitution a r t σ z.1).toFun z.2)) =
      (List.range (uses a b (σ x)).length).map
        (fun k => ((split (x,b) _ j).val.1.length,k)) := by
  unfold descendants
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp only [Function.comp_apply, List.getElem_map, List.getElem_finRange, List.getElem_range, Equiv.toFun_as_coe,
    Equiv.apply_symm_apply, ranks_inject]
  exact congrArg (Prod.mk _) (indexed _ ⟨i, by simpa using hi'⟩).property

/-- Supply a source and image index. All replacements realize that exact
split in the substituted term, without a search by variable name. -/
theorem edit_origin {R : Type} (a : Labels S R) (r : R) (σ : V → Expr S W) (w : W) (b : R)
    (o : Occurrences.Origin (fun p : V × R => uses a p.2 (σ p.1)) (w,b) (uses a r t)) :
    let j := (Occurrences.substitution a r t σ (w,b)).invFun o
    let q := (Occurrences.split (w,b) _ j).val
    ∃ p : Site S (Expr.subst σ t) w, ∀ y, uses a r (p.edit y) = q.1 ++ (y,b) :: q.2 :=
  locate a r b _ _ (Occurrences.split (w,b) _
    ((Occurrences.substitution a r t σ (w,b)).invFun o)).property

end Site
end SquareKit.DependentTheoryMaps
