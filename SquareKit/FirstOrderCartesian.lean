import SquareKit.FirstOrderRelative
import SquareKit.FirstOrderReduction

/-! Adjoin two structural families as ordinary indexed laws.
Keep the original calculus, including its choice of each law leaf.
Take the quotient of base terms by the existence of completed proofs. -/

namespace FirstOrderCompiler.Equation.Cartesian
open Term

variable {P : Ty → Ty → Type} {I : Type}

def point : Equation P := equate (.var (.here (Γ := []) (a := .unit))) .unit

def splitPair (a b : Ty) : Equation P :=
  let p : Term P [.prod a b] (.prod a b) := .var .here
  equate p (.pair (.fst p) (.snd p))

def plus (A : I → Equation P) : I ⊕ Option (Ty × Ty) → Equation P
  | .inl i => A i
  | .inr none => point
  | .inr (some (a, b)) => splitPair a b

theorem lawful_plus {A : I → Equation P} {B : Type} {m : Representation.Algebra P B}
    (h : ∀ i, Holds m (A i)) : ∀ i, Holds m (plus A i)
  | .inl i => h i
  | .inr none => fun _ => rfl
  | .inr (some (_, _)) => fun _ => rfl

end FirstOrderCompiler.Equation.Cartesian

namespace FirstOrderCompiler.Equation.Cartesian
open Term Representation

variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {a b c : Ty} {I : Type}
    {A : I → Equation P} {x y z : Term P Γ a}

abbrev Cert (A : I → Equation P) (x y : Term P Γ a) := Proof A (equate x y)

def flip (p : Cert A x y) : Cert A y x := one (.symm x y) p

def chain (p : Cert A x y) (q : Cert A y z) : Cert A x z := two (.trans x y z) p q

def replace (p : Cert A x y) (s : Sub P Γ Δ) : Cert A (subst s x) (subst s y) :=
  one (.inst x y s) p

def app (f : P a b) (p : Cert A x y) : Cert A (.prim f x) (.prim f y) :=
  (Reduction.under ⟨y, p⟩ f).proof

def left {u v : Term P Γ (.prod a b)} (p : Cert A u v) : Cert A (.fst u) (.fst v) :=
  one (.use u v (.fst (.var .here))) p

def right {u v : Term P Γ (.prod a b)} (p : Cert A u v) : Cert A (.snd u) (.snd v) :=
  one (.use u v (.snd (.var .here))) p

def both {u v : Term P Γ b} (p : Cert A x y) (q : Cert A u v) :
    Cert A (.pair x u) (.pair y v) :=
  chain (Reduction.left ⟨y, p⟩ u).proof (Reduction.right ⟨v, q⟩ y).proof

def terminate (t : Term P Γ .unit) : Cert (plus A) t .unit :=
  replace (zero (.law (A := plus A) (.inr none))) (Sub.pair Sub.terminal t)

def eta (t : Term P Γ (.prod a b)) :
    Cert (plus A) t (.pair (.fst t) (.snd t)) :=
  replace (zero (.law (A := plus A) (.inr (some (a, b))))) (Sub.pair Sub.terminal t)

def rebuild : {a : Ty} → (t : Term P Γ a) → Cert (plus A) t (assemble a (expose t))
  | .unit, t => terminate t
  | .base, t => zero (.refl t)
  | .prod _ _, t => chain (eta t) (both (rebuild (.fst t)) (rebuild (.snd t)))

end FirstOrderCompiler.Equation.Cartesian

namespace FirstOrderCompiler.Equation.Cartesian
open Term Representation Representation.Relative
variable {P : Ty → Ty → Type} {Γ : Ctx} {a b : Ty} {I : Type} (A : I → Equation P)

def provable (Γ : Ctx) : Setoid (Code P Γ) where
  r x y := Nonempty (Cert (plus A) x y)
  iseqv := ⟨fun x => ⟨zero (.refl x)⟩, fun ⟨p⟩ => ⟨flip p⟩,
    fun ⟨p⟩ ⟨q⟩ => ⟨chain p q⟩⟩

abbrev Carrier (Γ : Ctx) := Quotient (provable A Γ)
def denote (t : Term P Γ a) := pack (provable A Γ) a (expose t)

theorem same {x y : Term P Γ a} (p : Cert (plus A) x y) :
    denote A x = denote A y := by
  induction a with
  | unit => rfl
  | base => exact Quotient.sound (show Nonempty _ from ⟨p⟩)
  | prod a b ih jh => exact Prod.ext (ih (left p)) (jh (right p))

theorem together (a : Ty) (x y : Val (Code P Γ) a)
    (e : pack (provable A Γ) a x = pack (provable A Γ) a y) :
    Nonempty (Cert (plus A) (assemble a x) (assemble a y)) := by
  induction a with
  | unit => exact ⟨zero (.refl .unit)⟩
  | base => exact Quotient.exact e
  | prod a b ih jh =>
    obtain ⟨l⟩ := ih x.1 y.1 (congrArg Prod.fst e)
    obtain ⟨r⟩ := jh x.2 y.2 (congrArg Prod.snd e)
    exact ⟨both l r⟩

theorem readback {x y : Term P Γ a} (e : denote A x = denote A y) :
    Nonempty (Cert (plus A) x y) := by
  obtain ⟨q⟩ := together A a (expose x) (expose y) e
  exact ⟨chain (rebuild x) (chain q (flip (rebuild y)))⟩

def liftOp (f : P a b) :=
  descend (provable A Γ) a (fun x => denote A (.prim f (assemble a x))) (by
    intro x y e
    obtain ⟨h⟩ := together A a x y e
    exact same A (app f h))

def act : Algebra P (Carrier A Γ) := fun {_ _} f => (liftOp A f).val

theorem act_denote (f : P a b) (x : Term P Γ a) :
    act A f (denote A x) = denote A (.prim f x) :=
  ((liftOp A f).property (expose x)).trans (same A (app f (flip (rebuild x))))

theorem denote_pair (x : Term P Γ a) (y : Term P Γ b) :
    denote A (.pair x y) = (denote A x, denote A y) :=
  Prod.ext (same A (zero (.fst x y))) (same A (zero (.snd x y)))

theorem onto_denote (a : Ty) (y : Val (Carrier A Γ) a) :
    ∃ t : Term P Γ a, denote A t = y := by
  induction a with
  | unit => exact ⟨.unit, rfl⟩
  | base => exact Quotient.mk_surjective y
  | prod a b ih jh =>
    obtain ⟨x, e⟩ := ih y.1
    obtain ⟨z, g⟩ := jh y.2
    exact ⟨.pair x z, (denote_pair A x z).trans (Prod.ext e g)⟩

end FirstOrderCompiler.Equation.Cartesian
