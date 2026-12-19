import SquareKit.Internal.Cubical.SmoothInstanceChange
import SquareKit.Internal.Cubical.SmoothPathResult

/-! For a fixed rule and classifier the argument maps and computation
determine the whole instance. A path datum is determined by its line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    {E : AtType a b x} {T D : Ordinary.{u+1}} {q : T ⟶ D} {P : δ X ⟶ D}
    {Q : LocalOperations q} {s : SmallFibers.{u+1,u} q} {z : δ A ⟶ T}

theorem result_unique (S G : E.Result Q s P z) : S = G := by
  obtain ⟨i, j, k, v, t⟩ := S.unique E.first E.rest (classifyLocal s Q).square G
  rcases S with ⟨⟨_, _, _, _, _, _⟩, _, _, _, _⟩
  rcases G with ⟨⟨_, _, _, _, _, _⟩, _, _, _, _⟩
  cases i
  cases j
  cases k
  cases v
  cases t
  rfl

variable {m : Bool → (δ X ⟶ T)} {e : Along q P m} {H : Line (δ A) T}

theorem PathResult.unique (S G : PathResult E e Q s H) : S = G := by
  have d := e.line_ext (G.over.trans S.over.symm) (G.read.trans S.read.symm)
  rcases S with ⟨z, _, _, B⟩
  rcases G with ⟨y, _, _, C⟩
  change y = z at d
  subst y
  rw [result_unique B C]

end SquareKit.Cubical.SmoothModes.Crisp.AtType
