import Applications.Stack.Flow
import SquareKit.FirstOrderComparison

/-! Lift the existing primitive comparison to instructions and control.
Preserving the guard on related inputs is necessary for route equality. -/
namespace StackMachine.Flow
open FirstOrderCompiler FirstOrderRelations Relational

variable {P : Ty → Ty → Type} {a b : Ty} {s t : List Ty} (R : RelRep)

def Tails : ∀ s, Stack R.R s → Stack R.S s → Prop
  | [], _, _ => True
  | a :: s, x, y => Related R a x.1 y.1 ∧ Tails s x.2 y.2

def States (a : Ty) (s : List Ty) (x : Val R.R a × Stack R.R s)
    (y : Val R.S a × Stack R.S s) := Related R a x.1 y.1 ∧ Tails R s x.2 y.2

variable (l : {a b : Ty} → P a b → Val R.R a → Val R.R b)
  (r : {a b : Ty} → P a b → Val R.S a → Val R.S b)
  (g : R.R → Bool) (h : R.S → Bool)

def Guards : Prop := ∀ x y, R.Rel x y → g x = h y

theorem instruction (ok : Compatible R l r) (i : Instr P a s b t)
    {x y} (p : States R a s x y) :
    States R b t (runInstr l i x) (runInstr r i y) := by
  rcases p with ⟨u,v⟩
  cases i with
  | primitive op => exact ⟨ok op u,v⟩
  | terminal => exact ⟨trivial,v⟩
  | dup => exact ⟨⟨u,u⟩,v⟩
  | fst => exact ⟨u.1,v⟩
  | snd => exact ⟨u.2,v⟩
  | swap => exact ⟨⟨u.2,u.1⟩,v⟩
  | push => exact ⟨u.1,u.2,v⟩
  | pop => exact ⟨⟨u,v.1⟩,v.2⟩

theorem program (ok : Compatible R l r) (p : Program P a s b t)
    {x y} (e : States R a s x y) :
    States R b t (run l p x) (run r p y) := by
  induction p with
  | nil => exact e
  | cons i _ ih => exact ih (instruction R l r ok i e)

def Preserves : Prop :=
  ∀ {a b s t} (p : Flow P a s b t) {x y}, States R a s x y →
    States R b t (p.execute l g x).1 (p.execute r h y).1 ∧
      (p.execute l g x).2 = (p.execute r h y).2

theorem preserves (ok : Compatible R l r) (test : Guards R g h) : Preserves R l r g h := by
  intro a b s t p x y e
  induction p with
  | block p => exact ⟨program R l r ok p e,rfl⟩
  | note => exact ⟨e,rfl⟩
  | seq p q ih jh =>
    obtain ⟨u,v⟩ := ih e
    obtain ⟨w,z⟩ := jh u
    exact ⟨w,congrArg₂ Log.thenDo v z⟩
  | branch p q ih jh =>
    rcases x with ⟨⟨x,i⟩,z⟩
    rcases y with ⟨⟨y,j⟩,w⟩
    have eq := test i j e.1.2
    simp only [execute,eq]
    split
    · have res := ih (x := (x,z)) (y := (y,w)) ⟨e.1.1,e.2⟩
      exact ⟨res.1,congrArg (Log.turn _) res.2⟩
    · have res := jh (x := (x,z)) (y := (y,w)) ⟨e.1.1,e.2⟩
      exact ⟨res.1,congrArg (Log.turn _) res.2⟩

/-- Even equal arms show which guard ran. A primitive instruction by
itself tests each generator of the straight-line vocabulary. -/
theorem preserves_iff : Preserves R l r g h ↔ Compatible R l r ∧ Guards R g h := by
  refine ⟨fun e => ⟨?_, ?_⟩, fun k => preserves R l r g h k.1 k.2⟩
  · intro a b op x y u
    let p : Flow P a [] b [] := .block (.cons (.primitive op) .nil)
    exact (e p (x := (x,())) (y := (y,())) ⟨u,trivial⟩).1.1
  · intro x y u
    let skip : Flow P .unit [] .unit [] := .block .nil
    have path := congrArg Log.route
      (e (.branch skip skip) (x := (((),x),())) (y := (((),y),()))
        ⟨⟨trivial,u⟩,trivial⟩).2
    simpa [execute, skip, Log.turn] using path

theorem guard_exists :
    (∃ test, Guards R test h) ↔ ∀ x y z, R.Rel x y → R.Rel x z → h y = h z := by
  constructor
  · rintro ⟨test,k⟩ x y z p q
    exact (k x y p).symm.trans (k x z q)
  · intro k
    classical
    refine ⟨fun x => decide (∃ y, R.Rel x y ∧ h y = true), fun x y p => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨z,q,e⟩ => (k x y z p q).trans e, fun e => ⟨y,p,e⟩⟩

end StackMachine.Flow
