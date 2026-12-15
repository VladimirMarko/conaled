import Occurrences
import Mathlib.Logic.Function.Basic

/-! A path witnesses a single free leaf, even when renaming merges its label
with that of a sibling. The local Fin slots cannot be selected from outside. -/
namespace Focus
open SquareKit.DependentTheoryMaps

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

#print axioms uses_edit

private theorem locate_block {I X : Type} (f : I → List X) (is : List I)
    (l : List X) (x : X) (u : List X) (h : is.flatMap f = l ++ x :: u) :
    ∃ ps i qs a b, is = ps ++ i :: qs ∧ f i = a ++ x :: b ∧
      l = ps.flatMap f ++ a ∧ u = b ++ qs.flatMap f := by
  induction is generalizing l with
  | nil => simp at h
  | cons j js ih =>
    rw [List.flatMap_cons] at h
    have tail (a : List X) (hl : l = f j ++ a) (h' : js.flatMap f = a ++ x :: u) :
        ∃ ps i qs c b, j :: js = ps ++ i :: qs ∧ f i = c ++ x :: b ∧
          l = ps.flatMap f ++ c ∧ u = b ++ qs.flatMap f := by
      obtain ⟨ps,i,qs,c,b,he,hf,ha,hu⟩ := ih a h'
      exact ⟨j :: ps,i,qs,c,b,by simp [he],hf,by simp [hl,ha],hu⟩
    rcases List.append_eq_append_iff.mp h with ⟨a,hl,h'⟩ | ⟨b,hj,hb⟩
    · exact tail a hl h'
    · rcases List.cons_eq_append_iff.mp hb with ⟨rfl,h'⟩ | ⟨c,rfl,hu⟩
      · exact tail [] (by simp [hj]) h'
      · exact ⟨[],j,js,l,c,rfl,hj,rfl,hu⟩

private theorem locate_collect {R : Type} (a : Labels S R) (x : W) (b : R)
    (t : Expr S V) (r : R) (lift : W → V) (f : V → R → List (W × R))
    (leaf : ∀ v k l u, f v k = l ++ (x,b) :: u →
      v = lift x ∧ ∀ y, f (lift y) k = l ++ (y,b) :: u)
    (l u : List (W × R)) (h : collect a f r t = l ++ (x,b) :: u) :
    ∃ p : Site S t (lift x), ∀ y, collect a f r (p.edit (lift y)) = l ++ (y,b) :: u := by
  induction t generalizing l u r with
  | var v =>
    obtain ⟨e,hy⟩ := leaf v r l u h
    subst v
    exact ⟨.here _,hy⟩
  | app s xs ih =>
    let g := fun i => collect a (under f) (a s i) (xs i)
    obtain ⟨ps,i,qs,c,d,he,hi,hl,hu⟩ :=
      locate_block g (List.finRange (S.arity s)) l (x,b) u h
    have hn := List.nodup_finRange (S.arity s)
    rw [he] at hn
    have skip (j) (hj : j ∈ ps ∨ j ∈ qs) : j ≠ i := by
      rintro rfl
      simp only [List.nodup_append, List.nodup_cons] at hn
      exact hj.elim (fun hm => hn.2.2 j hm j (by simp) rfl) hn.2.1.1
    obtain ⟨p,hp⟩ := ih i (a s i) (Sum.inr ∘ lift) (under f) (by
      rintro (v|v) k l' u' e
      · simp [under] at e
      · obtain ⟨hv,hy⟩ := leaf v k l' u' e
        exact ⟨congrArg Sum.inr hv,hy⟩) c d hi
    refine ⟨.child i p, fun y => ?_⟩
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
theorem locate {R : Type} (a : Labels S R) (r b : R) (l u : List (V × R))
    (h : uses a r t = l ++ (x,b) :: u) :
    ∃ p : Site S t x, ∀ y, uses a r (p.edit y) = l ++ (y,b) :: u := by
  refine locate_collect a x b t r id (fun v k => [(v,k)]) ?_ l u h
  intro v k l' u' e
  cases l' <;> simp at e
  rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
  simp

#print axioms locate

private abbrev binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩

private def children (a b : Bool) (i : Fin 2) : Expr binary (Fin 1 ⊕ Bool) :=
  .var (.inr (if i.val = 0 then a else b))

private def pair (a b : Bool) : Expr binary Bool := .app () (children a b)

private def second : Site binary (pair false false) false :=
  .child (S := binary) (s := ()) (xs := children false false) 1 (.here (Sum.inr false))

example : second.edit true = pair false true := by
  apply congrArg (Expr.app (S := binary) (V := Bool) ())
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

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

private def labels : Labels binary Nat := fun _ _ => 7

example : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  obtain ⟨p,hp⟩ := locate (t := Expr.subst (fun _ => pair false false) (pair false false))
    (x := false) labels 0 7 [(false,7),(false,7)] [(false,7)] rfl
  exact ⟨p,hp true⟩

/-- Supply a source and image index. All replacements realize that exact
split in the substituted term, without a search by variable name. -/
theorem edit_origin {R : Type} (a : Labels S R) (r : R) (σ : V → Expr S W) (w : W) (b : R)
    (o : Occurrences.Origin (fun p : V × R => uses a p.2 (σ p.1)) (w,b) (uses a r t)) :
    let j := (Occurrences.substitution a r t σ (w,b)).invFun o
    let q := (Occurrences.split (w,b) _ j).val
    ∃ p : Site S (Expr.subst σ t) w, ∀ y, uses a r (p.edit y) = q.1 ++ (y,b) :: q.2 :=
  locate a r b _ _ (Occurrences.split (w,b) _
    ((Occurrences.substitution a r t σ (w,b)).invFun o)).property

example : (second.rename (fun _ => ())).edit () =
    Expr.rename (fun _ => ()) (second.edit true) :=
  second.natural (fun _ => ()) true

example : ∃ l b u, uses labels 0 (pair false false) = l ++ (false,b) :: u ∧
    uses labels 0 (second.edit true) = l ++ (true,b) :: u := by
  obtain ⟨l,b,u,h,k⟩ := second.uses_edit labels 0
  exact ⟨l,b,u,h,k true⟩

/-- Find the origin of the third output and edit via that origin. -/
example : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  let t := pair false false
  let σ := fun _ : Bool => t
  let j : Occurrences.Slot (false,7) (uses labels 0 (Expr.subst σ t)) :=
    .inr (.inr (.inl ⟨rfl⟩))
  have h := edit_origin (t := t) labels 0 σ false 7
    ((Occurrences.substitution labels 0 t σ (false,7)).toFun j)
  dsimp only at h
  rw [Equiv.left_inv] at h
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp true⟩

#print axioms edit_origin

#print axioms mark
#print axioms restore
#print axioms natural
#print axioms sibling
end Site
end Focus
