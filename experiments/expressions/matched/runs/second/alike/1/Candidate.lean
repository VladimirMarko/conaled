import Root

namespace Surface
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference
noncomputable section
variable {V : Type} {Ξ : List (Declaration V)} {Γ A B : Expression V}

def decl0 {e0 e1 e2 e3 e4 e5 : Expression V}
    (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (h0 : Derives Ξ (.has (.tm Γ A) e0))
    (h1 : Derives Ξ (.has (.tm Γ A) e1))
    (h2 : Derives Ξ (.has (.tm Γ A) e2))
    (h3 : Derives Ξ (.has (.tm Γ (identity A e0 e1)) e3))
    (h4 : Derives Ξ (.has (.tm Γ (identity A e1 e2)) e4))
    (h5 : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A e0))) e5)) :=
  (hB.transport h1 h2 h4 (hB.transport h0 h1 h3 h5))

def decl1 {e0 e1 e2 e3 e4 e5 e6 e7 e8 : Expression V}
    (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (h0 : Derives Ξ (.has (.tm Γ A) e0))
    (h1 : Derives Ξ (.has (.tm Γ A) e1))
    (h2 : Derives Ξ (.has (.tm Γ A) e2))
    (h3 : Derives Ξ (.has (.tm Γ (identity A e0 e1)) e3))
    (h4 : Derives Ξ (.has (.tm Γ (identity A e1 e2)) e4))
    (h5 : Derives Ξ (.has (.tm Γ (identity A e2 e0)) e5))
    (h6 : Derives Ξ (.has (.tm Γ (identity A e1 e1)) e6))
    (h7 : Derives Ξ (.has (.tm Γ (identity A e1 e1)) e7))
    (h8 : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A e0))) e8)) :=
  (hB.transport h2 h0 h5 (decl0 hB h1 h1 h2 h6 h4 (hB.transport h1 h1 h7 (decl0 hB h1 h1 h1 h6 h7 (hB.transport h1 h1 h6 (decl0 hB h0 h1 h1 h3 h7 h8))))))

end
end Surface
