import SquareKit.FirstOrderReduction
import Charge

namespace Bridge
open FirstOrderCompiler FirstOrderCompiler.Equation Supply

abbrev P (_ _ : Ty) := Bool
abbrev G := Term P [.base] .base
def x : G := .var .here
def f : G := .prim false x
def g : G := .prim true x
def mid : G := .prim false (.pair g f)
def body : Term P [.base,.base] .base := .prim false (.var .here)
def goal := equate (.letE x body) g

inductive Name where
  | left | copy | right
deriving Repr, DecidableEq

def ax : Name → Equation P
  | .left | .copy => equate f mid
  | .right => equate g mid

def manual : Proof ax goal :=
  two (.trans (.letE x body) f g) (zero (.beta x body))
    (two (.trans f mid g) (zero (.law (A := ax) .left))
      (one (.symm g mid) (zero (.law (A := ax) .right))))

theorem eventually_found :
    ∃ n, (findProof ax (fun _ => [.left,.copy,.right]) (fun _ _ _ => [false,true]) goal n).isSome := by
  refine (findProof_iff ax ?_ ?_ goal).mpr ⟨manual⟩
  · intro k
    exact ⟨0, fun _ _ => by cases k <;> simp⟩
  · intro a b p
    exact ⟨0, fun _ _ => by cases p <;> simp⟩

def pool : Pool P
  | [.base], .base => [.letE x body,f,mid,g]
  | _, _ => []

def candidates (ks : List Name) :=
  entry ax (.beta x body) :: labels ax ks [[.base]] [.base] pool

def original := candidates [.left,.copy,.right]
def alternate := candidates [.copy,.left,.right]

def lookup (rs : List (Label ax)) (n : Nat) :=
  (rules ax).ask (fun _ => rs) goal n

#eval original.length
#eval (rules ax).costs original 3 goal
#eval (lookup original 2).map used
#eval (lookup original 3).map used
#eval (lookup alternate 3).map used
#eval (lookup original 3).map (rules ax).nodes
#eval (lookup original 3).map ((rules ax).edges ((rules ax).explore original 3))

def picked : Proof ax goal := (lookup original 3).get (by decide +kernel)
def other : Proof ax goal := (lookup alternate 3).get (by decide +kernel)

theorem traces : used picked = [.left,.right] ∧ used other = [.copy,.right] := by
  decide +kernel

#print axioms traces

def flip : Interpretation P P := fun op => .prim (!op) (.var .here)
def target (k : Name) := image flip (ax k)

def translated (d : Proof ax goal) : Proof target (image flip goal) :=
  (lift flip (D := target) (A := ax) (fun k => zero (.law k))).transport
    (fun _ h => nomatch h) d

theorem retain :
    used (translated picked) = [.left,.right] ∧ used (translated other) = [.copy,.right] := by
  decide +kernel

def point : (a : Ty) → Val Bool a
  | .base => false
  | .unit => ()
  | .prod a b => (point a, point b)

def separate : {a b : Ty} → P a b → Val Bool a → Val Bool b
  | .base, .base, p, _ => p
  | _, b, _, _ => point b

def reduced (_ : Unit) := ax .left

theorem refuted : ¬ Nonempty (Proof reduced goal) := by
  rintro ⟨d⟩
  have h : false = true :=
    sound separate (A := reduced) (fun _ _ => rfl) d ((),false)
  contradiction


theorem local_stop :
    Reduction.suggest ax goal.lhs 1 = .ok ["b"] ∧
    Reduction.suggest ax goal.rhs 1 = .ok [] ∧
    (Reduction.run ax ['b'] goal.lhs).map Reduction.out = some f ∧
    Reduction.path f = none ∧ f ≠ g := by
  exact ⟨rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem cut : (lookup original 2).isSome = false := by decide +kernel

def loose (k : Name) := entry ax (.law k)
def leaves := [loose .left, loose .copy, loose .right, entry ax (.beta x body)]

theorem leaf_exhaustion (n : Nat) : (lookup leaves n).isSome = false := by
  have absent : ∀ e ∈ (rules ax).explore leaves n, e.1 ≠ goal := by
    induction n with
    | zero => simp [SquareKit.DependentTheoryMaps.Rules.explore]
    | succ n ih =>
      intro e he
      rw [SquareKit.DependentTheoryMaps.Rules.explore, List.mem_append] at he
      rcases he with h | h
      · exact ih e h
      obtain ⟨r,hr,hr'⟩ := List.mem_filterMap.mp h
      simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;>
        simp only [SquareKit.DependentTheoryMaps.Rules.fire] at hr' <;>
        split at hr' <;> cases hr' <;> simp only <;> decide +kernel
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨e,he,eq⟩ := ((rules ax).hit _ _).mp h
  exact absent e he eq

end Bridge
