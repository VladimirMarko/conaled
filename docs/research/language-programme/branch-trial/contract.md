# Contract assessment for #909

**Keep a local extension for typed open control.** The decisive new
requirement is a section over *every* index. The old declaration
`t(m)` inhabits `B(s(m))` (SquareKit/DependentPairDeclarations.lean,
`Rule.schema`). Neither that type nor the choice of an extra input in
#902 supplies the requested section. In the packet interpretation the
two requested sections even coincide at index 0. Requiring them to be
distinct everywhere would reject the intended client.

## A separating example

Fix N as Nat and s as successor. Run this snippet with
`direnv exec . lake env lean --stdin` after building Examples.FlagPacket.

```lean
import Examples.FlagPacket
open SquareKit.FlagPacket

structure DataAt (B : Nat → Type) where
  C : (k : Nat) → B k → Type
  d : Nat → Nat
  t : (m : Nat) → B (m + 1)
  u : (m : Nat) → C (m + 1) (t m)

def sparse : DataAt Fin :=
  ⟨fun _ _ => Unit, fun m => 2*m, fun m => ⟨m, Nat.lt_succ_self m⟩, fun _ => ()⟩

theorem missing : ¬ Nonempty ((k : Nat) → Fin k) :=
  fun ⟨z⟩ => Fin.elim0 (z 0)

def packets : DataAt (fun k => Fin (k + 2)) :=
  ⟨fun _ _ => Unit, fun m => 2*m, fun m => Policy.keep.select (m + 1) false, fun _ => ()⟩

example : Nonempty ((k : Nat) → Fin (k + 2)) :=
  ⟨fun k => Policy.zero.select k false⟩
example (k : Nat) : (Policy.keep.select k false).val = k := rfl
example : Policy.keep.select 0 true = Policy.zero.select 0 true := rfl
example : Policy.keep.select 6 true ≠ Policy.zero.select 6 true := by decide
```

I checked these cases with existing imports. The first choice of B
supports all seven declaration data but no section, since the open
context k : N admits the value 0. This defeats extending every such
interpretation unchanged, even if only one section is requested. The
second choice admits both with the expected observations. This test
covers declaration data only. I did not formalize soundness of the full
native calculus in these families or disprove conservativity for old
judgments. Existence of some term of an old type and derivability of
a judgment about a specified old term are different questions.

## Smallest useful contract

* Extend both signatures with Bit, its two constants, zero(k), keep(k)
  and choose(k,b,yes,no). All arguments bind zero variables. Require a
  formed context, k : N, b : Bit and both branches at B(k). Give each
  literal computation as a native `termEq` at B(k) with both branches
  typed. For policies with repeated literal tests, compose the outer
  equation with the selected child's equation by transitivity.
  This needs no general congruence. Replacing equal open arguments
  inside choose would require a congruence argument with common typed
  endpoints, as in SquareKit/DependentPairCongruence.lean.
* Embed the old proof trees via per-label certificates and
  `TheoryMap.transport` (SquareKit/DependentTheoryMaps.lean). Specify
  images for hypotheses too, or use empty proof assumptions. An open
  object context needs no proof holes. **Image rules alone miss mixed
  instances.** For example in x : N, b : Bit the pair at s(x) containing
  choose is outside the image of any old pair label. Provide mixed
  instances or derive the substituted judgments for the client.
  `StructuralRule` and declaration `Rule` already take arbitrary
  signatures. `ProjectionRule` fixes the old signature.
* For a fragment proof, take an arbitrary typed substitution into
  the extended context and reconstruct the selected section by policy
  induction on reindexed k and b. Reindex the body and its beta proof
  with that component. Preserve both the motive B(first(pair …))
  and the separate equality at B(k) from Examples/IndependentPacket.lean,
  `native` and `beta`. Test `TypedSubstitution.lift` with an extra
  unused Bit binder and s(x), assigning opposite bits so capture changes
  the result. Lifting needs formation of the substituted binder type.
  For exact translation compare the entire elimination expression after
  substitution, before computation. Check gate and nested differ there,
  and swap the alternatives at x = 5 to reverse 0 and 6. The low-first
  ordering in `FlagPacket.emit` makes this significant. Reuse
  `execute_body` for the semantic comparison at x+1, conditional on
  connecting the native selection to `Policy.select`.

## What stronger claims would cost

For *all* extended derivations, supply `TypedSubstitution.Local` for
every label including mixed instances, plus reindexing of remaining
hypotheses. `sumStep` can combine these proofs.
`fullProjectionLocal` in SquareKit/DependentProjectionPresentationSubstitution.lean
fixes the old signature. #904's `Administrative.erase` then removes
substitution instructions **within the enlarged theory**. To infer
conservativity one still needs reflection on old conclusions, for
example by eliminating detours through new terms in conversions and
transitivity, or by a derivation translation back fixing old judgments.
No such proof follows from syntax inclusion or the two computation rules.
Prioritize the fragment and leave this stronger claim open.

I assessed commit `e7e1f170182bf1a7bc4ad8b6b4e2ca9211c2a628` with the
shared brief and earlier programme evidence, including the recorded
syntax feasibility result. I saw no peer reports. The contract steps
above are design arguments from source inspection. Only the separating
example was run here, without a project rebuild or audit.
