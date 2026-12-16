import SquareKit.Internal.DependentJudgments.ReferencePath

namespace Dialect
open SquareKit SquareKit.Internal.DependentJudgments.Contextual SquareKit.Internal.DependentJudgments.Contextual.Reference
open GuardedTheory
noncomputable section
variable {V : Type} {Ξ : List (Declaration V)}
variable {Γ A x D d : Expression V}

/-- Turn a typed conversion into an object identity, retaining the reflexivity term. -/
def byConversion {a b : Expression V} (e : Derives Ξ (.eq (.tm Γ A) a b)) :
    Derives Ξ (.has (.tm Γ (identity A a b)) (reflexivity A b)) := by
  obtain ⟨ha,hb⟩ := e.eqOperands
  exact .convert (.reflexivity hb)
    (.congruence (.inr .identity) ![.ty Γ, .tm Γ A, .tm Γ A]
      (.identity hb hb) (.identity ha hb)
      (Fin.cases (.eqRefl hb.termFamily) (Fin.cases (.eqSymm e)
        (Fin.cases (.eqRefl hb) (fun i => nomatch i)))))

def rootProof (hx : Derives Ξ (.has (.tm Γ A) x))
    (hD : Derives Ξ (.has (.ty (path A x)) D))
    (hd : Derives Ξ (.has (.tm Γ (subTy D (root A x))) d))
    (selected : Derives Ξ (.has (.tm (path A x) D) (basedJ A x D d))) :
    Derives Ξ (.has (.tm Γ (identity (subTy D (root A x))
      (subTm (basedJ A x D d) (root A x)) d))
      (reflexivity (subTy D (root A x)) d)) :=
  byConversion (.eqTrans (.eqRefl (.subTm selected (.root hx))) (hx.basedJBeta hD hd))

end
end Dialect
