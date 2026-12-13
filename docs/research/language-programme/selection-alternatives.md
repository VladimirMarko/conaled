# Who selects the payload?

For [#902](https://github.com/VladimirMarko/conaled/issues/902), keep the
first-order compiler and distinguish two author requests. **A caller can
supply any element of the fiber with the existing primitives. Computing the
choice inside the term from a separate flag requires more under the ordinary
numeric encoding.** The difference is visible with three calls.

| Input before successor | Flag | Required fields | Supplied payload for the other interface |
|---|---|---|---|
| 5 | 0 | (6,0) | 0 |
| 5 | 1 | (6,6) | 6 |
| 4 | 1 | (5,5) | 5 |

Copying the index fails on the first row. A function of the flag alone
can pass the first two rows. The third row exposes it. More strongly,
every scalar result of the frozen [FirstOrder](../../../FirstOrder.lean)
grammar with [packet primitives](../../../Examples/LanguagePacket.lean)
must agree on rows 1 and 2 **or** rows 2 and 3. Each input does so.
Each unary operation preserves whichever equality holds. Products retain
this property separately for each leaf, projections select leaves and
let extends the environment with another related value. The proof below
covers arbitrary intermediate types and open let bodies. Apply it to
`.snd` of any proposed pair result. The numbers 0, 6, 5 violate both
equalities. Even adding arbitrary unary scalar operations and constants
would preserve the invariant by the same argument.

## What an author would change

* **Direct Lean.** With `k = x + 1`, take `v : Fin (k + 2)` and return
  `⟨k,v⟩`, or take a Boolean and construct the selected element by cases
  with bounds for zero and k. This supplies an independent specification.
  It leaves the native object-language derivation, exact quotation and
  execution of generated instructions to establish.
* **Supplied value.** Extend the source context by a variable of type
  `B(s x)`. Keep the native pair and second rules. Change the bounded
  term and executable representation so that the second component loads
  this variable. Erase the input to two naturals and use the ordinary
  term below. The caller owes the bound. A raw pair outside the bound
  is outside this input contract. [Recovery](../../../Examples/LanguagePacket.lean)
  after execution uses `recover_fields` on the specified packet. This also
  handles 7 in Fin 8, which a zero-or-index flag cannot select.
* **Computed choice.** If the caller supplies only x and a Boolean, a
  possible first-order instance adds a scalar operation on a product,
  e.g. multiplication on k and a bit represented by 0 or 1. Prove
  `k * 0 = 0` and `k * 1 = k`, the two bounds and the bit encoding
  invariant. This changes the primitive signature and interpreter.
  [StackMachine.compile_correct](../../../Applications/Stack/Machine.lean)
  quantifies over both. Its primitive instruction uses the supplied
  semantics, so this gives no implementation of multiplication on a
  machine lacking it. A source choice still needs a genuine typed rule
  or derivation, its translated quotation and its semantic agreement
  with multiplication. No new branching instruction, checker change
  or change to the categorical product laws follows from this example.

The negative result fixes both input layout and direct field observation.
Precomputing the payload in the caller, decoding the flag after execution
or choosing one program per flag changes the test. For the supplied-value
test, demand one program with the same index expression for both payloads
and compare the fields **before** recovery for every admissible input.

## Connecting the supplied value to the native proof

[Hofmann, §3.1.1](https://www.cs.uoregon.edu/research/summerschool/summer14/rwh_notes/ssdt.pdf#page=26)
gives an alternative to adding a selection operation. In a category with
families, for a type A over Γ, substitution f from Δ to Γ and a term v
of A reindexed along f, comprehension gives a unique substitution into
Γ.A projecting to f and taking the newest variable to v. The latter
equation expresses exactly which value must survive. Only these projection
equations are needed to test lookup here. Uniqueness and a general model
of the entire theory would be extra work.

For the computed example take A to be `B(s e)` over the input context,
where e denotes 5 at the test input. Under a substitution on that context
the supplied term must have the corresponding **reindexed** type.
[TypedClient](../../../Examples/DependentPairTypedClient.lean) already
uses a context with `y : B(n)` and a second β rule. In
[ComputedTyping](../../../Examples/DependentPairComputedTyping.lean)
the last component of `componentsFromTyped` instead uses the particular
declaration `t e`. Replace that premise in a separate client by variable
lookup and weaken the index derivation into the extended context.
Use the actual native compiler and check the resulting elimination term
against the quotation of the emitted code, including the variable in the
pack and the second motive. Changing only execution leaves
[the old quotation](../../../Examples/DependentPairSharedQuotation.lean)
printing `t e`. Test substitution back to `t e` for exact recovery of
the original raw term, alongside the unchanged
[original client](../../../Examples/DependentPairSharedClient.lean).
These are proposed native checks. The probe below takes x already
evaluated and checks only the first-order part.

The [Felix comma arrow](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Type.agda)
requires its two arrows to commute up to the chosen base equivalence
after the given functor actions. With function equality and input and
output encodings as comparisons, this suggests checking agreement on
encoded environments. Comparing only indices would validate copying.
Even equality of both values cannot recover syntax. For example, doubling
a successor and taking two successors of a double agree numerically and
have distinct trees. Keep quotation separate. For
[#870](https://github.com/VladimirMarko/conaled/issues/870) compare the
cost of reindexing this variable across binding presentations. For
[#481](https://github.com/VladimirMarko/conaled/issues/481) record which
inputs and primitive meanings the frontend admits.

## Reproducible scope

I inspected the sources at [149ef7f5](https://github.com/VladimirMarko/conaled/tree/149ef7f56b52eacda678efcc7526f7132eac154c)
and checked the following isolated file with `lake env lean -EhasSorry Flag.lean`
against existing build outputs. This was a focused elaboration check.
It included no integrated audit, CLI test, native extension or measurement
of author effort. The comprehension and multiplication proposals are
paper arguments. I saw the shared brief, issue, programme overview with
prior recommendations and earlier coordination messages. I had no
prior implementation role in this experiment and saw no sibling drafts.
This assessment gives no evidence of model diversity.

```lean
import Examples.LanguagePacket

namespace FlagTest
open FirstOrderCompiler SquareKit.LanguagePacket

def Rel : (a : Ty) → Val Nat a → Val Nat a → Val Nat a → Prop
  | .base, x, y, z => x = y ∨ y = z
  | .unit, _, _, _ => True
  | .prod a b, x, y, z => Rel a x.1 y.1 z.1 ∧ Rel b x.2 y.2 z.2

theorem var_rel {Γ a} (v : Var Γ a) {x y z : Val Nat (context Γ)}
    (h : Rel (context Γ) x y z) : Rel a (lookup v x) (lookup v y) (lookup v z) := by
  induction v with
  | here => exact h.2
  | there _ ih => exact ih h.1

theorem eval_rel {Γ a} (t : Term Op Γ a) {x y z : Val Nat (context Γ)}
    (h : Rel (context Γ) x y z) :
    Rel a (eval denote t x) (eval denote t y) (eval denote t z) := by
  induction t with
  | var v => exact var_rel v h
  | unit => trivial
  | pair _ _ i j => exact ⟨i h, j h⟩
  | fst _ i => exact (i h).1
  | snd _ i => exact (i h).2
  | letE _ _ i j => exact j (x := (x,_)) (y := (y,_)) (z := (z,_)) ⟨h, i h⟩
  | prim p _ i =>
    cases p with
    | succ => exact (i h).imp (congrArg (denote .succ)) (congrArg (denote .succ))
    | twice => exact (i h).imp (congrArg (denote .twice)) (congrArg (denote .twice))

theorem no_flag (t : Term Op [.base,.base] .base)
    (a : eval denote t (((),5),0) = 0)
    (b : eval denote t (((),5),1) = 6)
    (c : eval denote t (((),4),1) = 5) : False := by
  have h := eval_rel t (x := (((),5),0)) (y := (((),5),1)) (z := (((),4),1))
    ⟨⟨trivial, Or.inl rfl⟩, Or.inr rfl⟩
  rw [a, b, c] at h
  change 0 = 6 ∨ 6 = 5 at h
  exact absurd h (by decide)

def supplied : Term Op [.base,.base] (.prod .base .base) :=
  .pair (.prim .succ (.var (.there .here))) (.var .here)

theorem supplied_correct (x : Nat) (v : Fin (x + 1 + 2)) {s}
    (z : StackMachine.Stack Nat s) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) supplied).code s)
      ((((), x), v.val), z) = ((x+1, v.val), z) := by
  rw [StackMachine.compile_correct]
  rfl
end FlagTest
```
