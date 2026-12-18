import Applications.AD.ScalarSensitivity

/-! Shared and expanded computations can agree at every environment
while exposing different spaces of independent perturbations. -/
namespace Examples.ScopedSensitivity
open Applications.AD Applications.AD.Scalar Applications.Containers.OpenTerm
open SquareKit.DependentTheoryMaps
noncomputable section

def y : Term Unit := .var ()
def product := mul y y
def twice : Term (Fin 1 ⊕ Unit) := add (.var (.inl 0)) (.var (.inl 0))
def shared := letE product twice
def expanded := twice.subst (inlineArg product)
def primitive := letE (square y) twice

example : ports shared = [(),()] := rfl
example : ports expanded = [(),(),(),()] := rfl
example : ports primitive = [()] := rfl

theorem same : compile shared = compile expanded := beta product twice

theorem same_primitive : compile shared = compile primitive := by
  apply DMap.ext
  intro x
  rw [correct,correct]
  rfl

example : ¬ Nonempty (Addr shared ≃ Addr expanded) := by
  rintro ⟨e⟩
  exact (by decide : Fintype.card (Fin 2) ≠ Fintype.card (Fin 4)) (Fintype.card_congr e)

example (x : Fin 4 → ℝ) :
    (consumer expanded).primal x = x 0 * x 1 + x 2 * x 3 := by
  erw [independent]
  rfl

example (x : Unit → ℝ) (v : Unit → ℝ) :
    (compile shared).derivative x v =
      (x () * v () + x () * v ()) + (x () * v () + x () * v ()) := by
  unfold shared
  rw [let_rule product twice]
  rfl

def ignored : Term Unit := letE product (.var (.inr ()))
def shadow : Term Unit :=
  letE product (letE (.var (.inr ())) (.var (.inl 0)))

example : ports ignored = [(),(),()] := rfl
example : ports shadow = [(),(),()] := rfl
example : compile ignored = compile y := by
  apply DMap.ext
  intro x
  rw [correct,correct]
  rfl

example : compile shadow = compile y := by
  apply DMap.ext
  intro x
  rw [correct,correct]
  rfl

example : (consumer shadow).primal (![2,3,5] : Fin 3 → ℝ) = 5 := by
  erw [independent]
  rfl

def left : Term Bool := add (mul (.var false) (.var true)) (.var false)
def right : Term Bool := add (.var false) (mul (.var true) (.var false))

theorem agree : compile left = compile right := by
  apply DMap.ext
  intro x
  rw [correct,correct]
  change x false * x true + x false = x false + x true * x false
  rw [add_comm,mul_comm]

example : ports left = ports right := rfl

theorem separated :
    (consumer left).primal (![1,0,0] : Fin 3 → ℝ) ≠
      (consumer right).primal (![1,0,0] : Fin 3 → ℝ) := by
  change (1 : ℝ) * 0 + 0 ≠ 1 + 0 * 0
  norm_num

def point : Bool → ℝ := fun b => if b then -1 else 2

theorem cancellation :
    (compile left).derivative point (Pi.single false 1) = 0 := by
  change (2 : ℝ) * (Pi.single false 1 : Bool → ℝ) true +
    (-1) * (Pi.single false 1 : Bool → ℝ) false + (Pi.single false 1 : Bool → ℝ) false = 0
  simp

theorem slopes (x : Bool → ℝ) :
    weightAt left x (0 : Fin 3) = x true ∧ weightAt right x (0 : Fin 3) = 1 := by
  simp only [weightAt,← DMap.derivative_eq_fderiv]
  erw [HoleSensitivity.weight,HoleSensitivity.weight]
  let d := HoleSensitivity.injection (0 : Fin 3) (1 : ℝ)
  change (x false * d 1 + x true * d 0) + d 2 = x true ∧
    d 0 + (x true * d 2 + x false * d 1) = 1
  simp [d,HoleSensitivity.injection]

example : weightAt left point (0 : Fin 3) ≠ weightAt right point (0 : Fin 3) := by
  rw [(slopes point).1,(slopes point).2]
  exact (by norm_num : (-1 : ℝ) ≠ 1)

example (x : Unit → ℝ) : weightAt ignored x (0 : Fin 3) = 0 := by
  erw [weightAt,← DMap.derivative_eq_fderiv]
  erw [HoleSensitivity.weight]
  change HoleSensitivity.injection (0 : Fin 3) (1 : ℝ) 2 = 0
  simp [HoleSensitivity.injection]

example (x : Unit → ℝ) :
    weightAt expanded x ((address twice (inlineArg product)).symm
      ⟨(1 : Fin 2),(0 : Fin 2)⟩) =
    weightAt twice (fun v => eval realOps (inlineArg product v) x) (1 : Fin 2) *
      weightAt product x (0 : Fin 2) :=
  weight_subst twice (inlineArg product) x (1 : Fin 2) (0 : Fin 2)

example (x v : Unit → ℝ) :
    (compile expanded).derivative x v =
      ∑ i, ∑ j : Addr (inlineArg product ((ports twice).get i)),
        weightAt twice (fun a => eval realOps (inlineArg product a) x) i *
          (weightAt (inlineArg product ((ports twice).get i)) x j * v ()) := by
  exact path_sum twice (inlineArg product) x v

example (x : Bool → ℝ) :
    (compile left).derivative x (Pi.single false 1) =
      ∑ i ∈ Finset.univ.filter (fun i => (ports left).get i = false), weightAt left x i :=
  fiber left x false

example : ¬ Function.Injective (tie (ports left).get) := by
  rw [faithful]
  intro h
  exact (by decide : (0 : Fin 3) ≠ 2) (h (a₁ := (0 : Fin 3)) (a₂ := (2 : Fin 3)) rfl)

example : Function.Injective (tie (ports primitive).get) :=
  (faithful _).mpr (fun (i j : Fin 1) _ => Subsingleton.elim i j)

example (x : Bool → ℝ) (z : Bool) :
    (∑ i ∈ Finset.univ.filter (fun i => (ports left).get i = z), weightAt left x i) =
      ∑ i ∈ Finset.univ.filter (fun i => (ports right).get i = z), weightAt right x i :=
  (observe left right x).mp (by rw [agree]) z

def first : Site sig product () := .child (0 : Fin 2) (.here _)

example : ∃ l r, ports product = l ++ () :: r ∧
    ∀ u, ports (install (abstractAt first) u) = l ++ ports u ++ r := splice first

example : ports (install (abstractAt first) product) = [(),(),()] := by
  rfl

example (t : Term Unit) :
    compile (t.subst (fun _ => left)) = compile (t.subst (fun _ => right)) :=
  (contextual _ _).mpr (fun _ => agree) t

example : compile (left.rename (fun _ => ())) =
    tie (fun _ => ()) (consumer left) := by
  rw [compile_rename,compile,tie_comp]

open scoped ContDiff

example : ContDiff ℝ ∞ (eval realOps shared) := by
  rw [← show (compile shared).primal = eval realOps shared from funext (correct shared)]
  exact smooth shared

end
end Examples.ScopedSensitivity
