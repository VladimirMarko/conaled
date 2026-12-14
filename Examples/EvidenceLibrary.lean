namespace SquareKit.Author

abbrev WithProof (A : Type 1) (P : A → Prop) := Subtype P
def certify (A : Type 1) (P : A → Prop) (a : A) (h : P a) : WithProof A P := ⟨a,h⟩
def valueOf (A : Type 1) (P : A → Prop) (p : WithProof A P) : A := p.val
theorem reason (A : Type 1) (P : A → Prop) (p : WithProof A P) :
    P (valueOf A P p) := p.property

end SquareKit.Author
