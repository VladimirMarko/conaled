import Applications.Containers.Path

/-! Two disjoint subtree locations share one common path and retain
each unaffected sibling at the first divergence exactly once. -/
namespace Applications.Containers.Path
variable {P : Container} {T U : Type}

structure Fork (P : Container) (T : Type) where
  stem : List (Frame P T)
  tag : P.A
  i : P.B tag
  j : P.B tag
  ne : i ≠ j
  rest : {p : P.B tag // p ≠ i ∧ p ≠ j} → T
  left : List (Frame P T)
  right : List (Frame P T)

namespace Fork
variable (z : Fork P T)

def first : List P.Idx := z.stem.map address ++ ⟨z.tag,z.i⟩ :: z.left.map address
def second : List P.Idx := z.stem.map address ++ ⟨z.tag,z.j⟩ :: z.right.map address

theorem divergence : (⟨z.tag,z.i⟩ : P.Idx) ≠ ⟨z.tag,z.j⟩ :=
  fun e => z.ne (eq_of_heq (Sigma.mk.inj e).2)

theorem longest {xs : List P.Idx} (p : xs <+: z.first) (q : xs <+: z.second) :
    xs <+: z.stem.map address := by
  have aux (s : List P.Idx)
      (h : xs <+: s ++ ⟨z.tag,z.i⟩ :: z.left.map address)
      (k : xs <+: s ++ ⟨z.tag,z.j⟩ :: z.right.map address) : xs <+: s := by
    clear p q
    induction s generalizing xs with
    | nil =>
      cases xs with
      | nil => exact List.nil_prefix
      | cons a as =>
        exact (z.divergence ((List.cons_prefix_cons.mp h).1.symm.trans
          (List.cons_prefix_cons.mp k).1)).elim
    | cons a as ih =>
      cases xs with
      | nil => exact List.nil_prefix
      | cons b bs =>
        obtain ⟨e,u⟩ := List.cons_prefix_cons.mp h
        exact List.cons_prefix_cons.mpr ⟨e,ih u (List.cons_prefix_cons.mp k).2⟩
  exact aux _ p q

noncomputable section
open Classical

def children (x y : T) (p : P.B z.tag) : T :=
  if a : p = z.i then x else if b : p = z.j then y else z.rest ⟨p,a,b⟩

def build (a : P.Obj T → T) (x y : T) : T :=
  rebuild a z.stem (a ⟨z.tag,z.children (rebuild a z.left x) (rebuild a z.right y)⟩)

private def select (s : P.A) (k : P.B s) (f : P.B s → T) : Frame P T :=
  ⟨⟨s,k⟩,fun i => f i.1⟩

private theorem restore (s : P.A) (k : P.B s) (f : P.B s → T) :
    layer (select (P := P) s k f) (f k) = ⟨s,f⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext p
  let h : Hole (P.B s) T := ⟨k,fun q => f q.1⟩
  by_cases e : p = k
  · subst p; exact at_hole h _
  · exact away h _ _ e

variable (roll : P.Obj T ≃ T)

private theorem descend {s : P.A} {y : P.B s → T} {a : P.Idx} {qs : List P.Idx}
    (h : Valid roll (roll ⟨s,y⟩) (a :: qs)) :
    ∃ j : P.B s, a = ⟨s,j⟩ ∧ Valid roll (y j) qs := by
  generalize e : roll ⟨s,y⟩ = t at h
  cases h with
  | child r v j h =>
    cases roll.injective e
    exact ⟨j,rfl,h⟩

private theorem expose {t : T} {ps : List P.Idx} (h : Valid roll t ps) :
    ∃ fs : List (Frame P T), ∃ x : T, rebuild roll fs x = t ∧ fs.map address = ps := by
  obtain ⟨⟨fs,x⟩,e⟩ := (locations roll).surjective ⟨(t,ps),h⟩
  exact ⟨fs,x,Prod.mk.inj (congrArg Subtype.val e)⟩

theorem factor {t : T} {ps qs : List P.Idx} (h : Valid roll t ps) (k : Valid roll t qs)
    (hp : ¬ ps <+: qs) (hq : ¬ qs <+: ps) :
    ∃ f : Fork P T, ∃ x y, f.first = ps ∧ f.second = qs ∧ f.build roll x y = t := by
  induction h generalizing qs with
  | root => exact (hp List.nil_prefix).elim
  | child s u i hi ih =>
    cases qs with
    | nil => exact (hq List.nil_prefix).elim
    | cons a qs =>
      obtain ⟨j,rfl,hj⟩ := descend roll k
      by_cases e : i = j
      · subst j
        obtain ⟨f,x,y,rfl,rfl,ht⟩ := ih hj
          (fun h => hp (List.cons_prefix_cons.mpr ⟨rfl,h⟩)) (fun h => hq (List.cons_prefix_cons.mpr ⟨rfl,h⟩))
        refine ⟨{ f with stem := select s i u :: f.stem },x,y,rfl,rfl,?_⟩
        change roll (layer (select s i u) (f.build roll x y)) = _
        rw [ht,restore]
      · obtain ⟨l,x,hl,rfl⟩ := expose roll hi
        obtain ⟨r,y,hr,rfl⟩ := expose roll hj
        let f : Fork P T := ⟨[],s,i,j,e,fun p => u p.1,l,r⟩
        refine ⟨f,x,y,rfl,rfl,?_⟩
        change roll ⟨s,f.children (rebuild roll l x) (rebuild roll r y)⟩ = _
        rw [hl,hr]
        apply congrArg roll
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext p
        change f.children _ _ p = u p
        simp only [children,f]
        split
        · next eq => rw [eq]
        · split
          · next eq => rw [eq]
          · rfl

/-- One ordinary single-location edit, independently of the two-hole representation. -/
def Edit (t : T) (ps : List P.Idx) (x u : T) : Prop :=
  ∃ fs : List (Frame P T), ∃ a : T,
    rebuild roll fs a = t ∧ fs.map address = ps ∧ rebuild roll fs x = u

theorem Edit.valid {roll : P.Obj T ≃ T} {t u x : T} {ps : List P.Idx}
    (h : Edit roll t ps x u) : Valid roll t ps ∧ Valid roll u ps := by
  obtain ⟨fs,a,rfl,rfl,rfl⟩ := h
  exact ⟨(locations roll (fs,a)).2,(locations roll (fs,x)).2⟩

theorem Edit.unique {roll : P.Obj T ≃ T} {t u v x : T} {ps : List P.Idx}
    (h : Edit roll t ps x u) (k : Edit roll t ps x v) : u = v := by
  obtain ⟨fs,a,rfl,rfl,rfl⟩ := h
  obtain ⟨gs,b,e,d,rfl⟩ := k
  have h : (gs,b) = (fs,a) :=
    (locations roll).injective (Subtype.ext (Prod.ext e d))
  cases h; rfl

private theorem replace_at (s : P.A) (k : P.B s) (u : T → P.B s → T)
    (self : ∀ x, u x k = x) (other : ∀ x y p, p ≠ k → u x p = u y p)
    (l r : List (Frame P T)) (x y : T) :
    Edit roll (rebuild roll l (roll ⟨s,u (rebuild roll r x)⟩))
      (l.map address ++ ⟨s,k⟩ :: r.map address) y
      (rebuild roll l (roll ⟨s,u (rebuild roll r y)⟩)) := by
  let f : Frame P T := select s k (u x)
  have e (a : T) : layer f a = ⟨s,u a⟩ := by
    have h := restore (P := P) s k (u a)
    rw [self] at h
    have he : f = select s k (u a) := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext p
      exact other x a p.1 p.2
    rw [he,h]
  refine ⟨l ++ f :: r,x,?_,by rw [List.map_append]; rfl,?_⟩ <;>
    rw [rebuild_append] <;> simp only [rebuild,List.foldr_cons,e]

theorem edit_first (x y x' : T) :
    Edit roll (z.build roll x y) z.first x' (z.build roll x' y) := by
  apply replace_at roll z.tag z.i (fun a => z.children a (rebuild roll z.right y))
  · intro; simp [children]
  · intro a b p h; simp [children,h]

theorem edit_second (x y y' : T) :
    Edit roll (z.build roll x y) z.second y' (z.build roll x y') := by
  apply replace_at roll z.tag z.j (z.children (rebuild roll z.left x))
  · intro; simp [children,Ne.symm z.ne]
  · intro a b p h; simp [children,h]

/-- Both sequential orders are defined and give the shared rebuild. -/
theorem commute (x y x' y' : T) :
    (∃ u, Edit roll (z.build roll x y) z.first x' u ∧
      Edit roll u z.second y' (z.build roll x' y')) ∧
    (∃ v, Edit roll (z.build roll x y) z.second y' v ∧
      Edit roll v z.first x' (z.build roll x' y')) :=
  ⟨⟨_,z.edit_first roll x y x',z.edit_second roll x' y y'⟩,
   ⟨_,z.edit_second roll x y y',z.edit_first roll x y' x'⟩⟩

def interpreted (eval : T → U) : Fork P U where
  stem := z.stem.map ((D P).map eval)
  tag := z.tag
  i := z.i
  j := z.j
  ne := z.ne
  rest := eval ∘ z.rest
  left := z.left.map ((D P).map eval)
  right := z.right.map ((D P).map eval)

theorem reuse (a : P.Obj U → U) (eval : T → U)
    (law : ∀ y, eval (roll y) = a (P.map eval y))
    (cache : Fork P U) (ok : cache = z.interpreted eval) (x y : T) :
    eval (z.build roll x y) = cache.build a (eval x) (eval y) := by
  subst cache
  unfold build
  rw [Path.reuse roll a eval law z.stem _ rfl,law]
  apply congrArg (rebuild a (z.interpreted eval).stem)
  apply congrArg a
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext p
  change eval (z.children _ _ p) = (z.interpreted eval).children _ _ p
  simp only [children,interpreted,Function.comp_apply]
  by_cases h : p = z.i
  · simp only [h, ↓reduceDIte]
    exact Path.reuse roll a eval law _ _ rfl _
  · by_cases k : p = z.j
    · simp only [k,↓reduceDIte,z.ne.symm]
      exact Path.reuse roll a eval law _ _ rfl _
    · erw [dite_eq_right h,dite_eq_right k,dite_eq_right h,dite_eq_right k]

/-- Count one algebra application per rebuilt layer, starting from the
specified focus and any work already done below it. -/
def measured (a : P.Obj T → T) (fs : List (Frame P T)) (x : T × ℕ) : T × ℕ :=
  fs.foldr (fun f y => (a (layer f y.1),y.2+1)) x

theorem measured_eq (a : P.Obj T → T) (fs : List (Frame P T)) (x : T × ℕ) :
    measured a fs x = (rebuild a fs x.1,x.2 + fs.length) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (a (layer f (measured a fs x).1),(measured a fs x).2 + 1) = _
    rw [ih]
    rfl

theorem Edit.measured_cost {roll : P.Obj T ≃ T} {t u x : T} {ps : List P.Idx}
    (h : Edit roll t ps x u) :
    ∃ fs : List (Frame P T), fs.map address = ps ∧ measured roll fs (x,0) = (u,ps.length) := by
  obtain ⟨fs,m,rfl,rfl,rfl⟩ := h
  exact ⟨fs,rfl,by simp [measured_eq]⟩

def measuredBuild (a : P.Obj T → T) (x y : T) : T × ℕ :=
  let l := measured a z.left (x,0)
  let r := measured a z.right (y,0)
  measured a z.stem (a ⟨z.tag,z.children l.1 r.1⟩,l.2+r.2+1)

/-- Two independent path rebuilds repeat the common stem and the junction. -/
theorem savings (a : P.Obj T → T) (x y : T) :
    (z.measuredBuild a x y).1 = z.build a x y ∧
    (z.measuredBuild a x y).2 + (z.stem.length + 1) = z.first.length + z.second.length := by
  simp only [measuredBuild,measured_eq,build,first,second,List.length_append,List.length_map]
  refine ⟨trivial,?_⟩
  change _ = z.stem.length + ((z.left.map address).length + 1) +
    (z.stem.length + ((z.right.map address).length + 1))
  rw [List.length_map,List.length_map]
  omega

end
end Fork
end Applications.Containers.Path
