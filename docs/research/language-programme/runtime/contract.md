# Contract assessment of #1056 at faf11c5b

**Retain the specialization for an exact result claim.** Name and invoke a specific standalone executable. Report the observed exit status, stdout bytes and stderr bytes on specified arguments separately from the universal theorem about its pure calculation. An open equality and a simulation for the named provider alone leave an executable gap even on a clean installation. My nested replacement control below demonstrates it.

## What follows in Lean

The strongest evidence for the small executable is already in `experiments/expressions/materialize/Use.lean`, theorem `answer`. It projects `Receipt.lean:27–34`'s `closed` from the actual .once translation. It quantifies over both words and every stack. The independent interpretation in `correspondence/Client.lean` computes t = xy, u = tx, then ut. This agrees with `scope/words.forms:91–104`. Use exactly that generated Project and receipt in the checking module. Import the small pure implementation into the proof so the executable need not import the receipt.

Write A(x,y) = (xy)x(xy) for list concatenation and R(x,y,z) for `AuthorText.user_run AuthorText.user_example singleTail x y z`. For every x,y,w and supplier p, the following is a paper consequence of `answer`.

    R(x,y,p w) = (A(x,y), p w)
    R(x,y,p w) = (A(x,y), (w,()))  ↔  p w = (w,())

The reverse implication substitutes the equality. The forward implication projects the second component. The existing proof for fixed 0,1 is `frontier/Call.lean:12–28`. Its `restricted` handles a range of arguments. For a domain of triples require supplier equality on its projection onto w. The all-words version follows for an unrestricted domain. The result alone forgets the supplier entirely. The .forms project entry in `scope/Pair.forms` and ordinary `scope/Run.lean:31–44` fix 11, so checking only those cannot distinguish reversal. Keep both ordinary routes intact.

For a specialized calculation K with an explicit supplier parameter prove K(x,y,z) = R(x,y,z) for arbitrary z at singleTail. Rewriting by the preceding equation suffices. If K instead closes over p, prove equality at p w and separately discharge the supplier obligation. A simulation p w = q w transports the result to a selected logical implementation q by congruence. It needs the independent p w = (w,()) or equivalent. Equality between two wrong suppliers is insufficient. For this single client directly proving q w = (w,()) suffices. No second proof field is needed. If an implementation map substitutes under calls, compose the local equalities by congruence through a finite, well-founded pure calculation, covering every reachable intermediate input. A lemma only for the top-level argument sample need not apply to a transformed helper argument.

This yields extensional agreement for one translated program on data. It says nothing about executing the original stack code, preserving its instruction listing, costs or entry identity. For those claims exercise that route and inspect its dependencies. The five direct references discussed in `docs/research/language-programme/projects/entries.md:88–123` cannot validate the computation. Re-elaboration with changed instance selection may change the logical term itself. Recheck against the independent expectation in that environment before addressing any compiler replacements.

## Counterexamples checked in isolation

I compiled this self-contained test outside the checkout using the installed Lean 4.35.0 release eb6cafb7290e8bd5f2937522d8d804f58f02bafc on x86_64 Linux. The first word is deliberately constant to isolate the supplier obligation. This test does not build the actual scoped client.

```lean
abbrev W := List Bool
def rev (w : W) : W := w.reverse
@[implemented_by rev] def helper (w : W) : W := w
def provider (w : W) : W × Unit := (helper w, ())
@[implemented_by provider] def supply (w : W) : W × Unit := (w, ())
theorem sim (w : W) : supply w = provider w := rfl
theorem good (w : W) : provider w = (w, ()) := rfl
#print axioms sim
#print axioms good
def observe (w : W) := (([false,true,false,false,true] : W), supply w)
#eval observe [true,true]
#eval observe [true,false]
def main : IO Unit := do
  IO.println (repr (observe [true,true]))
  IO.println (repr (observe [true,false]))
```

`lean -j1 -EhasSorry -c Test.c Test.lean` reported zero axiom dependencies for both open theorems. The emitted C body of l_observe calls l_provider, which calls l_List_reverse___redArg directly. Searching C just for helper would miss that choice. Both #eval and the binary built with `leanc -o test Test.c` and invoked as `./test` retained 11 and returned **01 for 10**. The top-level simulation and the literal logical provider guarantee are both true. The missing obligation at helper fails by evaluating the proposed logical equation at 10. This defeats checking only supply → provider, including a map backed by an actual proof for that edge. A complete check would reject helper → rev for the open domain.

For a second run I replaced the helper line with

```lean
def helper (w : W) : W := dbg_trace "helper called"; w
```

The same open proofs still had zero axiom dependencies. The native binary returned both intended pairs and also wrote two lines of `helper called` to stderr, 28 bytes. A value-preserving trusted primitive may still be inappropriate for a promised quiet process. This is an established distinction if stderr is observed, harmless for the pure pair alone.

Lean's pinned `src/lean/Lean/Compiler/ImplementedByAttr.lean:45–68` checks types, universe arity and direct self-selection, with no semantic obligation. `LCNF/Main.lean:140–158,183–190` uses implementation choices when arranging compilation. A checked constant equality via `CSimpAttr.lean:40–70` can express full-domain pure substitution for appropriate constants, but the destination still has executable dependencies. This is source inspection, not a completeness argument for any particular scanner.

## Conditional admission and remaining work

1. Require exact source/translation association and the open pure bridge for the same executable definition. Prefer a baseline without custom replacements in the calculation. Distinguish a restricted supplier from a whole restricted binary. The reader, calculation, formatter, startup and driver remain in scope for a process claim.
2. For the map variant, connect each actual choice to a checked theorem about that very pair of constants, including reachable helpers of replacements. Cover executable dependencies and effective compiler choices, or explicitly name the trusted leaves with their value, effect and progress assumptions. Unknown, inconsistent or circular evidence warrants rejection for the claimed guarantee unless separately justified. Unsafe code or externals require a trusted contract or another implementation when logical simulation is unavailable. Count inspected roots, additional reachable choices, proofs, opaque dependencies and failures for each policy.
3. Bind the result to a clean coherent build, fixed paths and resolved imports, toolchain, options, emitted objects, linker inputs, installed binary and runtime libraries, then the actual invocation. Trust compilation, loading, runtime and host fidelity at the chosen observation. Record termination and I/O success for each run. A universal process claim needs a feasible input domain, resource and I/O premises, faithful parsing of x,y,w and formatting of the observed result, and control of any extra effects. A clean installation excludes the mixed-generation concern by assumption. It cannot exclude the two clean counterexamples above.
4. Keep kernel reduction, Lean evaluation, generated C inspection and binary execution distinct. Freeze independent arguments 0,1,11 and 0,1,10 with expected 01001 and unchanged tails, plus swapped 1,0 yielding 10110 and an empty case. Include harmless append-empty, drop, reversal and the nested helper. `frontier/Call.lean:33–43` already supplies useful logical controls. `scope/Compare.lean`'s captured binder distinguishes 0,1 from the all-empty blind spot. Validate process bytes and status independently. A direct binary observation on these inputs stands even if the stronger general admission is refused.

I inspected pinned repository sources and the local compiler, and ran only the two temporary tests above. The generalized criterion and proposed bridge are paper deductions. No integrated or original-client build, timing, actual installation audit, or production reuse evidence. I have no prior role in this decision. Inherited context included programme coordination messages alongside the supplied issue and brief. I neither accessed nor discussed the other #1056 assessments.
