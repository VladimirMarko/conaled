import SquareKit.Internal.Cubical.SmoothCrispInduction

/-! The computation type depends on the specified inducer. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} {p : A ⟶ K} {θ : δ (V p) ⟶ D} {q : M ⟶ D}
    {z : δ (V (last p θ q)) ⟶ M} (hz : z ≫ q = family p θ q)

def sides (p : A ⟶ K) (θ : δ (V p) ⟶ D) (q : M ⟶ D) (z : δ (V (last p θ q)) ⟶ M) :=
  fun b : Bool => if b then datum p θ q else delta (j (last p θ q)) ≫ z

theorem computation (hz : z ≫ q = family p θ q) :
    Vertical.Along q (delta (j (last p θ q)) ≫ family p θ q) (sides p θ q z) := by
  constructor
  intro b
  cases b
  · unfold sides
    simp only [Bool.false_eq_true, ite_false]
    erw [Category.assoc, hz]
  · exact datum_over p θ q

variable (p θ) {F : Composition q} (hF : F.Lawful)

theorem witness :
    ∃ w, w ≫ (computation (induce_over p θ hF)).display = 𝟙 _ ∧
      (computation (induce_over p θ hF)).line w = Line.const (datum p θ q) := by
  apply Vertical.Along.line_exists
  · have h := datum_over p θ q
    rw [Category.id_comp]
    intro X I s r
    exact congrArg (fun f => atLabel f s) h
  · intro b
    rw [Category.id_comp]
    cases b
    · exact (on_box p θ hF).symm
    · rfl
end SquareKit.Cubical.SmoothModes.Crisp
