import SquareKit.FirstOrderSupport

/-! Keep the product shape and binder structure of an open term while
eliminating unavailable primitive calls. Missing base positions carry unit.
A full result has exactly its original type. -/
namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P : Ty → Ty → Type} {A : Type} {a b : Ty}

abbrev Mask := Val (Option Unit)

/-- Keep product shape, replacing every missing base position by unit. -/
def narrow : (a : Ty) → Mask a → Ty
  | .base, x => if x.isSome then .base else .unit
  | .unit, _ => .unit
  | .prod a b, x => .prod (narrow a x.1) (narrow b x.2)

def cut : (a : Ty) → (m : Mask a) → Val A a → Val A (narrow a m)
  | .base, some _, x => x
  | .base, none, _ => ()
  | .unit, _, _ => ()
  | .prod a b, m, x => (cut a m.1 x.1,cut b m.2 x.2)

def full (a : Ty) := mapVal some a (point a)

theorem narrow_full (a : Ty) : narrow a (full a) = a := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact congrArg₂ Ty.prod ih jh

theorem cut_full (a : Ty) (x : Val A a) : HEq (cut a (full a) x) x := by
  induction a with
  | base | unit => rfl
  | prod a b ih jh =>
    change HEq (cut a (full a) x.1,cut b (full b) x.2) x
    have l := ih x.1
    have r := jh x.2
    have pair {A B C D : Type} {x : A} {y : B} {u : C} {v : D}
        (h : HEq x u) (k : HEq y v) : HEq (x,y) (u,v) := by cases h; cases k; rfl
    exact pair l r

def emptyCode (P : Ty → Ty → Type) (Γ : Ctx) : (a : Ty) → Term P Γ (narrow a (absent a))
  | .unit => .unit
  | .base => .unit
  | .prod a b => .pair (emptyCode P Γ a) (emptyCode P Γ b)

theorem empty_eval (op : Algebra P A) (ρ : Val A (context Γ)) (a : Ty) (x : Val A a) :
    eval op (emptyCode P Γ a) ρ = cut a (absent a) x := by
  induction a with
  | base | unit => rfl
  | prod a b ih jh => exact Prod.ext (ih _) (jh _)

def live : (Γ : Ctx) → Mask (context Γ) → Ctx
  | [], _ => []
  | a :: Γ, d => narrow a d.2 :: live Γ d.1

def project : (Γ : Ctx) → (d : Mask (context Γ)) →
    Val A (context Γ) → Val A (context (live Γ d))
  | [], _, _ => ()
  | a :: Γ, d, ρ => (project Γ d.1 ρ.1,cut a d.2 ρ.2)

def shrink : (v : Var Γ a) → (d : Mask (context Γ)) → Var (live Γ d) (narrow a (lookup v d))
  | .here, _ => .here
  | .there v, d => .there (shrink v d.1)

theorem lookup_shrink (v : Var Γ a) (d : Mask (context Γ)) (ρ : Val A (context Γ)) :
    lookup (shrink v d) (project Γ d ρ) = cut a (lookup v d) (lookup v ρ) := by
  induction v with
  | here => rfl
  | there _ ih => exact ih _ _
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P : Ty → Ty → Type} {A : Type} {a b : Ty}

def changeResult (e : a = b) (t : Term P Γ a) : Term P Γ b := e ▸ t

theorem change_eval (e : a = b) (t : Term P Γ a) (f : Algebra P A) (ρ : Val A (context Γ)) :
    HEq (eval f (changeResult e t) ρ) (eval f t ρ) := by cases e; rfl

structure Piece (P : Ty → Ty → Type) (Γ : Ctx) (a : Ty) where
  mark : Mask a
  code : Term P Γ (narrow a mark)

def blank (P : Ty → Ty → Type) (Γ : Ctx) (a : Ty) : Piece P Γ a :=
  ⟨absent _, emptyCode P Γ a⟩

theorem accepted (m : Mask a) (h : (collect a m).isSome) : m = full a := by
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp h
  rw [← some_collect _ _ _ e,to_point _ x]
  rfl

theorem narrow_eq (m : Mask a) (h : (collect a m).isSome) : narrow a m = a := by
  rw [accepted m h,narrow_full]

variable (keep : Policy P)

/-- Drop the application including its argument if the primitive is missing
or its input is incomplete. -/
def adapt (p : P a b) (u : Piece (Allowed keep) Γ a) : Piece (Allowed keep) Γ b :=
  if h : keep _ _ p then
    if k : (collect a u.mark).isSome then
      ⟨full b,changeResult (narrow_full b).symm (.prim ⟨p,h⟩ (changeResult (narrow_eq _ k) u.code))⟩
    else blank _ _ _
  else blank _ _ _

def prune : {Γ : Ctx} → {a : Ty} → Term P Γ a → (d : Mask (context Γ)) → Piece (Allowed keep) (live Γ d) a
  | _, _, .unit, _ => ⟨(),.unit⟩
  | _, _, .var v, d => ⟨lookup v d,.var (shrink v d)⟩
  | _, _, .pair t u, d =>
    let x := prune t d
    let y := prune u d
    ⟨(x.mark,y.mark),.pair x.code y.code⟩
  | _, _, .fst t, d => let x := prune t d; ⟨x.mark.1, .fst x.code⟩
  | _, _, .snd t, d => let x := prune t d; ⟨x.mark.2, .snd x.code⟩
  | _, _, .prim p t, d => adapt keep p (prune t d)
  | _, _, .letE t u, d =>
    let x := prune t d
    let y := prune u (d,x.mark)
    ⟨y.mark,.letE x.code y.code⟩

theorem adapt_mark (p : P a b) (u : Piece (Allowed keep) Γ a) :
    (adapt keep p u).mark = partialOp keep trivialOp p u.mark := by
  unfold adapt partialOp
  split
  · split
    · next k => obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp k; rw [e]; rfl
    · next k => rw [Option.not_isSome_iff_eq_none.mp k]; rfl
  · rfl

theorem prune_mark (t : Term P Γ a) (d : Mask (context Γ)) :
    (prune keep t d).mark = eval (partialOp keep trivialOp) t d := by
  induction t with
  | var | unit => rfl
  | pair _ _ ih jh => exact Prod.ext (ih _) (jh _)
  | fst _ ih => exact congrArg Prod.fst (ih _)
  | snd _ ih => exact congrArg Prod.snd (ih _)
  | prim p t ih => exact (adapt_mark keep p _).trans (congrArg _ (ih _))
  | letE t u ih jh => simp only [prune,eval,jh,ih]
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P : Ty → Ty → Type} {A : Type} {a b : Ty} (keep : Policy P)

theorem adapt_eval (p : P a b) (u : Piece (Allowed keep) Γ a)
    (g : Algebra P A) (ρ : Val A (context Γ)) (x : Val A a)
    (h : eval (restrict keep g) u.code ρ = cut a u.mark x) :
    eval (restrict keep g) (adapt keep p u).code ρ =
      cut b (adapt keep p u).mark (g p x) := by
  let goal (v : Piece (Allowed keep) Γ b) := eval (restrict keep g) v.code ρ = cut b v.mark (g p x)
  change goal (adapt keep p u)
  unfold adapt
  split
  · split
    · next k =>
      dsimp only [goal]
      have original : HEq (cut a u.mark x) x := by rw [accepted _ k]; exact cut_full _ _
      apply eq_of_heq
      refine HEq.trans (change_eval _ _ _ _) ?_
      refine HEq.trans ?_ (cut_full b (g p x)).symm
      apply heq_of_eq
      apply congrArg (g p)
      exact eq_of_heq ((change_eval _ _ _ _).trans ((heq_of_eq h).trans original))
    · exact empty_eval _ _ _ _
  · exact empty_eval _ _ _ _

theorem prune_eval (t : Term P Γ a) (d : Mask (context Γ)) (g : Algebra P A)
    (ρ : Val A (context Γ)) :
    eval (restrict keep g) (prune keep t d).code (project Γ d ρ) =
      cut a (prune keep t d).mark (eval g t ρ) := by
  induction t with
  | unit => rfl
  | var v => exact lookup_shrink v _ _
  | pair _ _ ih jh => exact Prod.ext (ih _ _) (jh _ _)
  | fst _ ih => exact congrArg Prod.fst (ih _ _)
  | snd _ ih => exact congrArg Prod.snd (ih _ _)
  | prim p t ih => exact adapt_eval keep p _ g _ _ (ih _ _)
  | letE t u ih jh =>
    simp only [prune,eval,ih]
    exact jh (d,(prune keep t d).mark) (ρ,eval g t ρ)
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P : Ty → Ty → Type} {A : Type} {a b c : Ty}

def changeInput (e : a = c) (t : Term P [a] b) : Term P [c] b := e ▸ t

theorem input_eval (e : a = c) (t : Term P [a] b) (f : Algebra P A)
    (x : Val A a) (y : Val A c) (h : HEq x y) :
    eval f (changeInput e t) ((),y) = eval f t ((),x) := by
  cases e
  rw [eq_of_heq h]
  rfl

variable (keep : Policy P)

def output (t : Term P [a] b) :=
  prune keep t ((),full a)

theorem output_check (t : Term P [a] b) :
    (collect b (output keep t).mark).isSome = check keep t := by
  unfold output
  rw [prune_mark]
  rfl

/-- Remove unavailable calls using one Boolean admission proof. Preserve lets
that survive removal of a whole primitive application. -/
def compact (t : Term P [a] b) (h : check keep t) : Term (Allowed keep) [a] b :=
  changeInput (narrow_full a) (changeResult (narrow_eq (output keep t).mark ((output_check keep t).trans h))
    (output keep t).code)

theorem compact_sound (t : Term P [a] b) (h : check keep t) :
    Implements keep t (compact keep t h) := by
  intro X g x
  unfold compact
  rw [input_eval _ _ _ _ x (cut_full a x)]
  have original : HEq (cut b (output keep t).mark (eval g t ((),x))) (eval g t ((),x)) := by
    rw [accepted _ ((output_check keep t).trans h)]
    exact cut_full _ _
  exact eq_of_heq ((change_eval _ _ _ _).trans
    ((heq_of_eq (prune_eval keep t ((),full a) g ((),x))).trans original))
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation
variable {P : Ty → Ty → Type} {A : Type} {a b : Ty} {keep : Policy P}

/-- Even if the supplied algebra has no extension on A, its result is
determined by the partial semantics of the original term. -/
theorem Implements.collect_eq {t : Term P [a] b} {u : Term (Allowed keep) [a] b}
    (h : Implements keep t u) (op : Algebra (Allowed keep) A) (x : Val A a) :
    collect b (eval (partialOp keep op) t ((),mapVal some a x)) = some (eval op u ((),x)) := by
  have i : Preserves op (restrict keep (partialOp keep op)) some := by
    intro a b p v
    dsimp only [restrict,partialOp]
    rw [dite_eq_left p.property,collect_some]
    rfl
  have e := natural_realize u _ _ _ _ _ i x
  unfold realize at e
  rw [← h _ (partialOp keep op),← e,collect_some]

end FirstOrderCompiler.Support
