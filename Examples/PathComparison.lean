import Examples.InterpretedPaths

/-! Check two paths on the common program or all programs. -/
namespace SquareKit.FiniteTheory.Translation
open FirstOrderCompiler

structure Endpoint where
  name : String
  labels : List Nat

structure Fork where
  source : Vocabulary
  program : Program source
  n : Nat
  m : Nat
  left : Destination source n
  right : Destination source m
  first : View n
  second : View m

def Job.endpoint (j : Job) (e : Endpoint) : Except String (Destination j.source j.n) := do
  unless e.labels.length = j.n + 1 do throw s!"expected {j.n+1} labels for {e.name}"
  return ⟨j.target,Interpretation.compose j.first j.second,← fetch j.models e.name⟩

/-- Both jobs must declare the same source and program rows. Use the left
term as the common program, and check the right vocabulary before transport. -/
def fork (xs ys : List Row) (name : String) (a b : Endpoint) : Except String Fork := do
  let l ← read xs
  let r ← read ys
  unless l.name = name do throw s!"unknown program {name}"
  unless xs.takeWhile (· != ["middle"]) = ys.takeWhile (· != ["middle"]) do
    throw "expected identical source declarations and program"
  if h : r.source = l.source then
    return ⟨l.source,l.term,l.n,r.n,← l.endpoint a,h ▸ (← r.endpoint b),view a.labels,view b.labels⟩
  throw "incompatible source vocabularies"

inductive Test where
  | all
  | empty
  | separate (x v y w l r : Nat)

namespace Fork
variable (d : Fork)

def link : Link d.n d.m := fun x y => d.first x = d.second y

instance : DecidableRel d.link := fun x y => inferInstanceAs (Decidable (d.first x = d.second y))

def Covered : Prop := ∃ x y, d.link x y

instance : Decidable d.Covered := by unfold Covered; infer_instance

def Across : Prop :=
  StackMachine.Across (Link.representation d.link) d.left.images d.right.images
    (meaning d.left.model) (meaning d.right.model)

def Preserves : Prop := Destination.Preserves d.link d.left d.right

def Guarantee : Test → Prop
  | .all => d.Covered ∧ d.Across ∧ d.Preserves
  | .empty => ¬d.Covered ∧ d.Preserves ∧ (d.Across ↔ Link.HasConstantPair d.source d.link)
  | .separate x v y w l r =>
    ¬ d.Across ∧ ¬ d.Preserves ∧
    ∃ (a b : Value d.n) (c e : Value d.m),
      a.val = x ∧ b.val = v ∧ c.val = y ∧ e.val = w ∧ d.link a c ∧ d.link b e ∧
      (d.left.result d.program a b).val = l ∧ (d.right.result d.program c e).val = r ∧
      ¬ d.link (d.left.result d.program a b) (d.right.result d.program c e)

def accepts : Test → Bool
  | .all => decide (d.Covered ∧ Destination.Local d.link d.left d.right)
  | .empty => decide (¬d.Covered)
  | .separate x v y w l r =>
    if hx : x < d.n+1 then if hv : v < d.n+1 then if hy : y < d.m+1 then if hw : w < d.m+1 then
      let a : Value d.n := ⟨x,hx⟩
      let b : Value d.n := ⟨v,hv⟩
      let c : Value d.m := ⟨y,hy⟩
      let e : Value d.m := ⟨w,hw⟩
      let i := eval d.left.pulled d.program (((),a),b)
      let j := eval d.right.pulled d.program (((),c),e)
      decide (d.link a c ∧ d.link b e ∧ i.val = l ∧ j.val = r ∧ ¬ d.link i j)
    else false else false else false else false

theorem across_iff : d.Across ↔ d.Preserves ∧ Link.HasConstantPair d.source d.link :=
  Destination.across

theorem sound (t : Test) (h : d.accepts t = true) : d.Guarantee t := by
  cases t with
  | all =>
    rw [accepts,decide_eq_true_iff] at h
    have k := Destination.local_iff.mp h.2
    exact ⟨h.1,d.across_iff.mpr k,k.1⟩
  | empty =>
    rw [accepts,decide_eq_true_iff] at h
    have k : d.Preserves := fun _ x _ y _ hxy _ => (h ⟨x,y,hxy⟩).elim
    exact ⟨h,k,d.across_iff.trans (and_iff_right k)⟩
  | separate x v y w l r =>
    rw [accepts] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hx hv hy hw
    have e := of_decide_eq_true h
    have fail : ¬d.Preserves := by
      intro keep
      have k := keep d.program _ _ _ _ e.1 e.2.1
      rw [Destination.result_eq,Destination.result_eq] at k
      exact e.2.2.2.2 k
    refine ⟨fun z => fail (d.across_iff.mp z).1,fail,⟨x,hx⟩,⟨v,hv⟩,⟨y,hy⟩,⟨w,hw⟩,rfl,rfl,rfl,rfl,?_⟩
    rw [Destination.result_eq,Destination.result_eq]
    exact e
end Fork

namespace Fork
open FirstOrderCompiler

def check (xs ys : List Row) (name : String) (a b : Endpoint) (t : Test) : Bool :=
  match fork xs ys name a b with
  | .error _ => false
  | .ok d => d.accepts t

structure Evidence (left right name : String) (a b : Endpoint) (t : Test) : Prop where
  valid : ∃ d, fork (rows left) (rows right) name a b = .ok d ∧ d.Guarantee t

theorem certify {left right name : String} {xs ys : List Row} {a b : Endpoint} {t : Test}
    (l : rows left = xs) (r : rows right = ys) (e : check xs ys name a b t = true) :
    Evidence left right name a b t := by
  constructor
  rw [l,r]
  unfold check at e
  cases eq : fork xs ys name a b with
  | error _ => rw [eq] at e; contradiction
  | ok d =>
    rw [eq] at e
    exact ⟨d,rfl,d.sound t e⟩

end Fork
end SquareKit.FiniteTheory.Translation
