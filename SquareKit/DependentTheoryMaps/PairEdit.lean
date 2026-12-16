import SquareKit.DependentTheoryMaps.Site

/-! Free leaf addresses, residual sites and joint reconstruction. -/
namespace SquareKit.DependentTheoryMaps.Site
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V W : Type} {t : Expr S V} {x y : V}

def path : {V : Type} → {t : Expr S V} → {x : V} → Site S t x → List Nat
  | _, _, _, .here _ => []
  | _, _, _, .child i p => i.val :: path p

theorem path_rename (p : Site S t x) (f : V → W) : path (p.rename f) = path p := by
  induction p generalizing W with
  | here => rfl
  | child i p ih => exact congrArg (i.val :: ·) (ih _)

theorem separate (p : Site S t x) (q : Site S t y) (h : p.path <+: q.path) :
    p.path = q.path := by
  induction p with
  | here => cases q; rfl
  | child i p ih =>
    cases q with
    | child j q =>
      obtain ⟨eq,h⟩ := List.cons_prefix_cons.mp h
      obtain rfl := Fin.ext eq
      exact congrArg (i.val :: ·) (ih q h)

theorem unique (p : Site S t x) (q : Site S t y) (h : p.path = q.path) :
    (⟨x,p⟩ : Σ v, Site S t v) = ⟨y,q⟩ := by
  induction p with
  | here => cases q; rfl
  | child i p ih =>
    cases q with
    | child j q =>
      obtain ⟨eq,h⟩ := List.cons.inj h
      obtain rfl := Fin.ext eq
      cases ih q h
      rfl

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V : Type} {t : Expr S V} {x y : V}

theorem residual (p : Site S t x) (q : Site S t y) (ne : p.path ≠ q.path) (v : V) :
    ∃ r : Site S (p.edit v) y, r.path = q.path := by
  induction p with
  | here => cases q; exact (ne rfl).elim
  | @child V s xs x i p ih =>
    cases q with
    | child j q =>
      rw [edit]
      by_cases h : i = j
      · subst j
        obtain ⟨r,eq⟩ := ih q (fun e => ne (congrArg (i.val :: ·) e)) (.inr v)
        have mk : ∃ z : Site S (Function.update xs i (p.edit (.inr v)) i) (.inr y),
            z.path = q.path := by
          rw [Function.update_self]
          exact ⟨r,eq⟩
        obtain ⟨z,hz⟩ := mk
        exact ⟨.child i z,congrArg (i.val :: ·) hz⟩
      · have mk : ∃ z : Site S (Function.update xs i (p.edit (.inr v)) j) (.inr y),
            z.path = q.path := by
          rw [Function.update_of_ne (Ne.symm h)]
          exact ⟨q,rfl⟩
        obtain ⟨z,hz⟩ := mk
        exact ⟨.child j z,congrArg (j.val :: ·) hz⟩

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V : Type} {t : Expr S V} {x y : V}

/-- Requires the path of a free site. An unchecked address could point
to a hidden local. Use the rank-based interface for external input. -/
def put : List Nat → {V : Type} → Expr S V → V → Expr S V
  | [], _, .var _, v => .var v
  | j :: js, _, .app s xs, v =>
    if h : j < S.arity s then
      let i : Fin (S.arity s) := ⟨j,h⟩
      .app s (Function.update xs i (put js (xs i) (.inr v)))
    else .app s xs
  | _, _, t, _ => t

theorem put_edit (p : Site S t x) (v : V) : put p.path t v = p.edit v := by
  induction p with
  | here => rfl
  | child i p ih => simp [path,put,edit,ih]

/-- Copy the common path once. The specification in `serial` requires
distinct free leaf paths in this tree. -/
def both : List Nat → List Nat → {V : Type} → Expr S V → V → V → Expr S V
  | j :: js, k :: ks, _, .app s xs, v, w =>
    if h : j < S.arity s then
      let i : Fin (S.arity s) := ⟨j,h⟩
      if g : k < S.arity s then
        let l : Fin (S.arity s) := ⟨k,g⟩
        if i = l then
          .app s (Function.update xs i (both js ks (xs i) (.inr v) (.inr w)))
        else
          .app s (Function.update (Function.update xs i (put js (xs i) (.inr v)))
            l (put ks (xs l) (.inr w)))
      else .app s xs
    else .app s xs
  | _, _, _, t, _, _ => t

theorem serial (p : Site S t x) (q : Site S t y) (ne : p.path ≠ q.path) (v w : V) :
    both p.path q.path t v w = put q.path (p.edit v) w := by
  induction p with
  | here => cases q; exact (ne rfl).elim
  | child i p ih =>
    cases q with
    | child j q =>
      by_cases e : i = j
      · subst j
        have g := ih q (fun h => ne (congrArg (i.val :: ·) h)) (.inr v) (.inr w)
        simp [path,both,edit,put,g]
      · simp [path,both,edit,put,e,Function.update_of_ne (Ne.symm e),put_edit]

theorem swap (p : Site S t x) (q : Site S t y) (v w : V) :
    both p.path q.path t v w = both q.path p.path t w v := by
  induction p with
  | here => cases q; rfl
  | child i p ih =>
    cases q with
    | child j q =>
      by_cases e : i = j
      · subst j
        simp [path,both,ih q (.inr v) (.inr w)]
      · simp [path,both,e,Ne.symm e,Function.update_comm e]

theorem commute (p : Site S t x) (q : Site S t y) (ne : p.path ≠ q.path) (v w : V) :
    ∃ r : Site S (p.edit v) y, ∃ s : Site S (q.edit w) x,
      r.path = q.path ∧ s.path = p.path ∧
      both p.path q.path t v w = r.edit w ∧ r.edit w = s.edit v := by
  obtain ⟨r,hr⟩ := residual p q ne v
  obtain ⟨s,hs⟩ := residual q p (Ne.symm ne) w
  have h : both p.path q.path t v w = r.edit w := by
    rw [serial p q ne,← hr,put_edit]
  refine ⟨r,s,hr,hs,h,?_⟩
  rw [← h,swap p q,serial q p (Ne.symm ne),← hs,put_edit]

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
open Positions
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V X R : Type} {t : Expr S V} {x : V}

def mask {n : Nat} (f : V → Bool) : Fin n ⊕ V → Bool :=
  Sum.elim (fun _ => false) f

def walk : {V : Type} → (V → Bool) → Expr S V → List (List Nat)
  | _, f, .var x => if f x then [[]] else []
  | _, f, .app s xs => (List.finRange (S.arity s)).flatMap fun i =>
    (walk (mask f) (xs i)).map (i.val :: ·)

def Sized (f : V → Bool) (g : V → R → List X) :=
  ∀ x r, (g x r).length = if f x then 1 else 0

theorem Sized.next {f : V → Bool} {g : V → R → List X} (h : Sized f g) {n : Nat} :
    Sized (mask (n := n) f) (under g) := by
  intro v r
  cases v with
  | inl => rfl
  | inr x => exact h x r

theorem lengths {I Y : Type} (l : List I) (f : I → List X) (g : I → List Y)
    (h : ∀ i, (f i).length = (g i).length) :
    (l.flatMap f).length = (l.flatMap g).length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.length_append,h,ih]

variable (a : Labels S R)

theorem walk_length (t : Expr S V) (f : V → Bool) (g : V → R → List X)
    (h : Sized f g) (r : R) :
    (walk f t).length = (collect a g r t).length := by
  induction t generalizing r with
  | var v =>
    rw [walk,collect,h v r]
    split <;> rfl
  | app s xs ih =>
    rw [walk,collect]
    apply lengths
    intro i
    rw [List.length_map]
    exact ih i _ _ h.next _

theorem at_block {I : Type} [DecidableEq I] (l : List I) (i : I)
    (hi : i ∈ l) (w : I → List X) (n : Nat) (u : X) (h : (w i)[n]? = some u) :
    (l.flatMap w)[((l.takeWhile (· != i)).flatMap w).length + n]? = some u := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    by_cases eq : j = i
    · subst j
      simp only [List.flatMap_cons,List.takeWhile_cons,
        bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.flatMap_nil,
        List.length_nil,Nat.zero_add]
      rw [List.getElem?_append_left (by
        exact List.getElem?_eq_some_iff.mp h |>.choose)]
      exact h
    · have ne : (j != i) = true := by simp [eq]
      simp only [List.flatMap_cons,List.takeWhile_cons,ne,↓reduceIte,List.length_append]
      rw [List.getElem?_append_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))

theorem index (p : Site S t x) (f : V → Bool) (g : V → R → List X)
    (h : Sized f g) (hx : f x = true) (r : R) :
    (walk f t)[(prefixUses a p r g).length]? = some p.path := by
  induction p generalizing r with
  | here => simp [prefixUses,walk,path,hx]
  | @child V s xs x i p ih =>
    let w := fun j => (walk (mask f) (xs j)).map (j.val :: ·)
    have eq (j) : (w j).length = (collect a (under g) (a s j) (xs j)).length :=
      (List.length_map ..).trans (walk_length a _ _ _ h.next _)
    rw [walk,prefixUses,List.length_append,← lengths _ _ _ eq]
    apply at_block _ i (List.mem_finRange i) w
    simp only [w,List.getElem?_map,ih _ _ h.next hx,Option.map_some,path]

theorem reference (r : R) (t : Expr S V) (n : Nat) :
    (walk (fun _ => true) t)[n]? =
      (lookup a r t n).map fun p => p.2.path := by
  cases h : lookup a r t n with
  | none =>
    have bound := (lookup_none a r t n).mp h
    rw [List.getElem?_eq_none (by
      rw [walk_length a _ _ (fun x k => [(x,k)]) (by intro _ _; rfl) r]
      exact bound)]
    rfl
  | some p =>
    obtain ⟨x,p⟩ := p
    have g := index a p (fun _ => true) (fun x k => [(x,k)])
      (by intro _ _; rfl) rfl r
    rw [(lookup_exact a r t n x p h).1] at g
    exact g

end SquareKit.DependentTheoryMaps.Site
