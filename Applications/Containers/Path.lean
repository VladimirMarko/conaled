import Applications.Containers.Calculus

/-! Finite paths into a recursive container. No well-foundedness of the
whole tree is needed to follow a finite list of child addresses. -/
namespace Applications.Containers.Path
variable {P : Container} {T U : Type}

abbrev Frame (P : Container) (T : Type) := (D P).Obj T

/-- At each step check the constructor and descend into that actual child. -/
inductive Valid (roll : P.Obj T ≃ T) : T → List P.Idx → Prop where
  | root (t : T) : Valid roll t []
  | child (s : P.A) (y : P.B s → T) (p : P.B s) {ps : List P.Idx} :
    Valid roll (y p) ps → Valid roll (roll ⟨s,y⟩) (⟨s,p⟩ :: ps)

def address (f : Frame P T) : P.Idx := ⟨f.1.1,f.1.2⟩

noncomputable section

def layer (f : Frame P T) (x : T) : P.Obj T :=
  run (plug P) ⟨f.1,fun p => Option.elim p x f.2⟩

def rebuild (a : P.Obj T → T) (fs : List (Frame P T)) (t : T) : T :=
  fs.foldr (fun f x => a (layer f x)) t

theorem rebuild_append (a : P.Obj T → T) (fs gs : List (Frame P T)) (t : T) :
    rebuild a (fs ++ gs) t = rebuild a fs (rebuild a gs t) := by
  simp [rebuild, List.foldr_append]

variable (roll : P.Obj T ≃ T)

private theorem valid (fs : List (Frame P T)) (t : T) :
    Valid roll (rebuild roll fs t) (fs.map address) := by
  induction fs with
  | nil => exact .root t
  | cons f fs ih =>
    obtain ⟨⟨s,p⟩,k⟩ := f
    let h : Hole (P.B s) T := ⟨p,k⟩
    apply Valid.child s (fill h (rebuild roll fs t)) p
    rw [show fill h (rebuild roll fs t) p = _ from at_hole h _]
    exact ih

private theorem recover (f g : Frame P T) (x y : T)
    (e : address f = address g) (h : roll (layer f x) = roll (layer g y)) :
    f = g ∧ x = y := by
  obtain ⟨⟨s,p⟩,l⟩ := f
  obtain ⟨⟨r,q⟩,k⟩ := g
  cases e
  have u := roll.injective h
  have v : fill (I := P.B s) ⟨p,l⟩ x = fill ⟨p,k⟩ y :=
    eq_of_heq (Sigma.mk.inj u).2
  constructor
  · have : l = k := by
      funext i
      exact (away ⟨p,l⟩ x i.1 i.2).symm.trans ((congrFun v i.1).trans (away ⟨p,k⟩ y i.1 i.2))
    cases this; rfl
  · exact (at_hole ⟨p,l⟩ x).symm.trans ((congrFun v p).trans (at_hole ⟨p,k⟩ y))

private theorem unique (fs gs : List (Frame P T)) (x y : T)
    (h : rebuild roll fs x = rebuild roll gs y) (e : fs.map address = gs.map address) :
    fs = gs ∧ x = y := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => exact ⟨rfl,h⟩
    | cons => contradiction
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨a,b⟩ := List.cons.inj e
      obtain ⟨rfl,k⟩ := recover roll f g (rebuild roll fs x) (rebuild roll gs y) a h
      obtain ⟨rfl,l⟩ := ih gs k b
      exact ⟨rfl,l⟩

private theorem exists_path {t : T} {ps : List P.Idx} (h : Valid roll t ps) :
    ∃ fs : List (Frame P T), ∃ x : T, rebuild roll fs x = t ∧ fs.map address = ps := by
  induction h with
  | root t => exact ⟨[],t,rfl,rfl⟩
  | child s y p _ ih =>
    obtain ⟨fs,x,h,rfl⟩ := ih
    let f : Frame P T := ⟨⟨s,p⟩,fun i => y i.1⟩
    refine ⟨f :: fs,x,?_,rfl⟩
    change roll (layer f (rebuild roll fs x)) = _
    rw [h]
    apply congrArg roll
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext q
    let k : Hole (P.B s) T := ⟨p,fun i => y i.1⟩
    change fill k (y p) q = y q
    by_cases e : q = p
    · subst q; exact at_hole k _
    · exact away k _ _ e

/-- The address is checked against the actual tree, including at the root.
No focused subtree or sibling data are supplied on the right. -/
def locations : List (Frame P T) × T ≃ {z : T × List P.Idx // Valid roll z.1 z.2} :=
  Equiv.ofBijective (fun z => ⟨(rebuild roll z.1 z.2,z.1.map address),valid roll z.1 z.2⟩) (by
    constructor
    · rintro ⟨fs,x⟩ ⟨gs,y⟩ e
      obtain ⟨h,k⟩ := Prod.mk.inj (congrArg Subtype.val e)
      obtain ⟨rfl,rfl⟩ := unique roll fs gs x y h k
      rfl
    · rintro ⟨⟨t,ps⟩,h⟩
      obtain ⟨fs,x,e,k⟩ := exists_path roll h
      exact ⟨(fs,x),Subtype.ext (Prod.ext e k)⟩)

/-- A cached frame must carry the interpretation of every untouched sibling. -/
theorem reuse (a : P.Obj U → U) (eval : T → U)
    (law : ∀ y, eval (roll y) = a (P.map eval y))
    (fs : List (Frame P T)) (cached : List (Frame P U))
    (correct : cached = fs.map ((D P).map eval)) (x : T) :
    eval (rebuild roll fs x) = rebuild a cached (eval x) := by
  subst cached
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change eval (roll (layer f (rebuild roll fs x))) =
      a (layer ((D P).map eval f) (rebuild a _ (eval x)))
    rw [law, ← ih]
    apply congrArg a
    obtain ⟨⟨s,p⟩,l⟩ := f
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (fill_map eval (I := P.B s) ⟨p,l⟩ (rebuild roll fs x)).symm

end
end Applications.Containers.Path
