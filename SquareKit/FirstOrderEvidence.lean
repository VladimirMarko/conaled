import SquareKit.FirstOrderEquations
import SquareKit.Institutions.Capabilities

/-! Sentences go forward, models go back. Semantic evidence lifts a
proposition. Proof objects retain a selected tree. -/
namespace FirstOrderCompiler.Equation
open SquareKit.Institutions
variable {P Q : Ty → Ty → Type} {I J : Type} (A : I → Equation P)

structure Model where
  carrier : Type
  meaning : {a b : Ty} → P a b → Val carrier a → Val carrier b
  valid : ∀ k, Holds meaning (A k)

def setting : Setting where
  Sentence := Equation P
  Model := Model A
  Evidence m e := PLift (Holds m.meaning e)

def proofs : Proofs (setting A) where
  Proof := Proof A
  interpret m _ p := ⟨sound m.meaning m.valid p⟩

variable {A} {D : J → Equation Q} (i : Interpretation P Q)
  (cert : ∀ k, Proof D (image i (A k)))

def reduct (m : Model D) : Model A where
  carrier := m.carrier
  meaning := Interpretation.pull i m.meaning
  valid k := (image_iff m.meaning i _).mp (sound m.meaning m.valid (cert k))

def connection : Connection (setting A) (setting D) where
  sentence := image i
  reduct := reduct i cert
  evidence m e p := ⟨(image_iff m.meaning i e).mpr p.down⟩

theorem reflects : (connection i cert).Reflects :=
  ⟨fun m e ⟨p⟩ => ⟨⟨(image_iff m.meaning i e).mp p.down⟩⟩⟩

def proofMap : ProofMap (connection i cert) (proofs A) (proofs D) where
  map _ d := (lift i cert).transport (fun _ h => nomatch h) d
  commutes _ _ _ := rfl

end FirstOrderCompiler.Equation
