import SquareKit.Internal.Cubical.SmoothBoxInputRun

/-! Interpret assignments of the two bodies and compare fresh applications
on both sides of substitution, including the unprojected computation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {I J K L M T : Type v}

variable (f : Assignment I J K L) (g : Assignment K L M T)
    (s : Valuation N K L) (t : Valuation N M T)

def act : Valuation N I J :=
  ⟨fun i => endpoint s (f.points i), fun j => datum s (f.loops j),
    fun i => typed s (f.points i), fun j => over s (f.loops j)⟩

theorem endpoint_subst (x : Endpoint I) :
    endpoint s (x.subst f) = endpoint (act f s) x := by cases x <;> rfl

theorem datum_subst (x : Loop J) :
    datum s (x.subst f) = datum (act f s) x := by cases x <;> rfl

theorem act_unit : act (identity K L) s = s := rfl

theorem act_paste : act f (act g t) = act (f.paste g) t := by
  have p := funext fun i => (endpoint_subst g t (f.points i)).symm
  have q := funext fun j => (datum_subst g t (f.loops j)).symm
  unfold act at *
  congr

namespace Comparison
variable {A X B : Presheaf.Context.{u+1}}
    {π : A ⟶ B} {b : X ⟶ A} {x : A ⟶ X} {G : AtType π b x}
    {R W : Ordinary.{u+1}} {q : R ⟶ W} {P P' : δ X ⟶ W} {z z' : δ A ⟶ R}
    {Q : LocalOperations q} {c : SmallFibers.{u+1,u} q}

theorem same (S : G.Result Q c P z) (J : G.Result Q c P' z') (a : P = P') (d : z = z') :
    S.parameter = J.parameter ∧ S.firstMap = J.firstMap ∧ S.pathMap = J.pathMap ∧
    S.value = J.value ∧ S.beta = J.beta := by
  subst P' z'
  rw [AtType.result_unique S J]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Comparison

variable (a : Input I J) (S : Run E s (a.subst f)) (J₀ : Run E (act f s) a)

theorem run_subst :
    S.parameter = J₀.parameter ∧ S.firstMap = J₀.firstMap ∧ S.pathMap = J₀.pathMap ∧
    S.value = J₀.value ∧ S.beta = J₀.beta :=
  Comparison.same (c := N.marked.box_small (SmallFibers.pull N.small N.h))
    S J₀ (endpoint_subst f s a.endpoint) (datum_subst f s a.datum)

theorem square_subst :
    line S = line J₀ ∧ square S = square J₀ := by
  obtain ⟨v, t⟩ := (run_subst f s a S J₀).2.2.2
  exact ⟨congrArg N.marked.boxPaths.line v,
    congrArg (fun L => N.marked.boxPaths.line (Line.traceMap L)) t⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
