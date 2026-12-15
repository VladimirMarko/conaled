# #1099 · Alternative using the existing argument checker

**Keep explicit arguments as the first option. Test a second, independently approved draft before committing to a language for selecting calls.** This works today for a requirement about a fixed position in a proof. For a requirement about an old occurrence that must survive an edit, also require a justified correspondence or ask again. Neither a fixed position nor a full reference establishes that history.

Sources and tests use `5b5a74ecd6157e74e56b1276267d90e6054f5775`. Paths below start at `experiments/expressions/` unless stated otherwise. I saw the shared brief, captured issue, inherited coordination messages, previous #1040 reports and #1119 published evidence. No prior participation in this design known. No other #1099 reports consulted.

## A second draft without new notation

In `omit/transfer/ordinary.forms`, keep the imports, cross and the complete across header. Independently choose this body for across.

```text
(fn ((t X)) (chain guess guess guess guess (cross guess guess guess guess guess (cb t)) guess))
```

Read this draft as a predicate on ordinary proofs. Never submit its wildcards to inference. They can include a whole proof Lean could not guess. Preserve the current check from the actual assisted draft to the expansion and both installations. In addition run `changed approved expanded` and require `none`. This can be done inside the existing inspection process. The separate `--reference` flag already means exact agreement and should keep its meaning.

* `reuse/Choice.lean` (`Expands`, `changed_sound`, `inspect_sound`) keeps the ordered entries, theorem type, lambda names and domains, function positions and every argument outside a wildcard. The reader folds applications to the left and wraps the theorem parameters as lambdas (`correspondence/Reader.lean`, `term`, `readEntry`). Consequently the first chain proof must have head cross and sixth argument exactly `(cb t)`. Parenthesizing the application spine differently has no effect.
* `reuse/Inspect.lean:33–60` already derives agreement of the resolved bodies for both snapshots from the two existing checks against the same expansion, for a proof entry with a body. The second `changed` adds a constraint on that very expansion. No new environment capture or second traversal of installed bodies is needed. A corollary identifying a projected argument after these checks is a proposed proof by inversion, not an existing theorem I checked.
* `correspondence/Source.lean` checks freshness and resolves through the ordered binder context. Here cb has index 4 and t index 0. The current globals and `levels` rule determine the constants and their levels, including the special zero for splitBit. This example uses monomorphic cross. An arbitrary author-specified instantiation needs an independent expected level list and a resolved comparison. A selection based only on spelling inherits any change to the resolver's level policy. Imported theorem pinning compares the interface. Checking the chosen constant alone gives no independent specification of that theorem's proof.
* The person must approve cb, the scope and the chosen argument position. Generating a draft from the first installation can protect later edits after review. It cannot catch a wrong first choice on its own. The source-to-draft comparison in `omit/verify.py`, actual input selection and environment acquisition remain host responsibilities. `omit/omit.py:differences` skips absent positions and serves diagnosis only.

## What the controls separate

I ran the existing reader and `changed` on the following explicit edits. All seven edited ordinary files compiled in isolation. The frozen exact comparison below uses a second call to `changed` with the guess-free ordinary file, equivalent here to entry equality. I also ran actual `Inspect.lean` with the second draft on the two original builds and on both accepted edits' ordinary installations. All four accepted. The rejections concern the draft check. No separate installations of rejected edits were inspected.

| Edit | Approved draft | Frozen ordinary | Interpretation |
|---|---|---|---|
| Original | pass | pass | Same selected witness |
| Change cb to other at first crossing | reject | reject | All assisted routes already spell this witness explicitly. Merely rerunning on edited source willingly takes the new choice. |
| Swap parameters cb and other, preserving the reference by name | reject | reject | cb now has index 1. A checked permutation could preserve the selection. |
| Append unused parameter u of type X before the inner t | reject | reject | cb now has index 5. With a checked insertion the old choice can be lifted. |
| Expand the first crossing into chain and symmetry | reject | reject | The specified cross call disappeared even though cb remains. |
| Apply symmetry twice to the selected cb proof | reject | reject | The same witness name occurs inside a different proof. |
| Apply symmetry twice to ed in the second crossing | pass | reject | Useful freedom if only the first crossing matters. |
| Duplicate the first crossing twice inside the second proof | pass | reject | A fixed argument is still correct. A claim that there is just one descendant would be unsupported. |

Write P for the original first proof, Q for the second and T for the full chain at t. The duplicate replaces Q with a chain from c through a to e, using symmetry of P and then T. The original left position and two new occurrences all satisfy the same local test. One history can retain the old P on the left and copy it to the right. Another can move it right and put a copy on the left. Even comparing every reference of the final tree cannot distinguish those histories. A policy about *this path in each revision* can accept both. A policy protecting *the original occurrence* must ask or require edit evidence. This distinction also applies if there is a unique textual match after a deletion and fresh insertion.

`Examples/ScopedSites.lean` (repository root, Edits.erased, carried, duplicated, indices) and `docs/research/scoped-editing.md` give a precise zero, one or multiple image test for an actual finite substitution of free uses. Keep the source slot with the edit. Recheck the target under the transported binder assignment. General proof applications with bound arguments and text edits lack that bridge. For the bounded experiment, require a new approval across an unaccounted revision, even if the draft passes. A known edit disjoint from the selected site can justify retention. A duplicate demands an explicit choice among descendants or a preapproved policy.

## Inference, size and limits

The genuine inference control is the uniqueness proof. `omit/cases.py` produces loose-guess and change-guess. Lean successfully filled the four initial chain arguments in the loose version with endpoints expressed using afterMap. `changed` against change-guess rejected that expansion and accepted change.forms. Writing the desired arguments 2 and 4 directly increases the normalized body from 272 to 307 bytes. A separate copy of change-guess retains 8,231 bytes for the whole file, against 8,248 for the exact file. A caller who wants these nested endpoints can simply write the extra 35 bytes. A requirement is valuable if the caller also needs to detect later legal changes or monitor the inference policy itself.

On across the independent body takes 95 normalized ASCII bytes against 124 explicit. With header and closing LF the declaration takes 477 against 506. The full draft takes **645 against 674**, saving just 29. Copying the reviewed prefix reduces fresh typing, equally available to both approaches. Approval and storage still cover it. The actual individual source already costs 686 with the witness present, so the two full inputs would cost 1,331. Repairing other to cb takes one identifier edit. The reorder and insertion each require renewing or transporting the header, while the body stays fixed. The existing check only identifies across on failure. Budget a local diagnostic if this alternative is used.

The strongest case for the proposed local requirements is sparse choices in a large changing proof. Avoid repeating the header, unrelated definitions and all ancestors as authored text. Retain a resolved site, its binding identities, head, selected levels and exact argument as needed. Charge the stored review context and edit evidence separately. Compare against the second draft on the same permutation, insertion and duplicate, including a duplicate inside an unselected argument. Require an actual checked transport or a new review, then change just one duplicate to other and verify the chosen one is protected. Measure approvals and failed attempts in addition to bytes. This experiment did not test such an implementation, an arbitrary universe or human author effort.

Keep complete comparison where the claim is agreement with an independently prescribed proof, including the unselected ed step. Keep checking all resolved references of the actual expansion even with a local intent test. The installed-reference check alone will faithfully reproduce an unintended expansion. Conversely, the direct five-constant check in `docs/research/language-programme/projects/entries.md` is enough for its stated top-level selection. It gives no evidence about a local supplied argument or its correspondence through an edit.

## Reproduction and cost

One serial via offer without a reference spent 1.281, 2.374, 1.181, 5.772 and 5.603 seconds in proposal, recovery, ordinary build and two inspections. A separate Lean interpreter loop over already-read entries took 27.6 ms total for 1,000 successful across draft checks, 29.2 ms for the exact control and 301.7 ms for 1,000 rejected uniqueness checks. These are single loop observations, excluding parsing, imports and diagnosis. They do not establish a speed advantage. Repeating the entire inspector to add one predicate pays the environment cost again.

From the repository root in the development shell, with prebuilt read-only dependencies for this pin, use a private directory. All generated files and Lean outputs below are private. No shared build, integrated validation or audit was run.

```sh
set -eu
p=5b5a74ecd6157e74e56b1276267d90e6054f5775
d=$(mktemp -d)
export PATH="$(dirname "$(elan which lean)"):$PATH"
export LEAN_PATH="$(printf '%s:' "$d" "$PWD/.lake/build/lib/lean" "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
export PYTHONPATH="$d"
git archive "$p" scripts/forms.py experiments/expressions/{correspondence,reuse,omit,finite,semigroups} | tar xf - -C "$d"
cd "$d"
cp scripts/forms.py experiments/expressions/reuse/{Suggest.lean,Inspect.lean,Choice.lean,assist.py} experiments/expressions/correspondence/{Source,Reader}.lean experiments/expressions/omit/{omit,verify}.py .
for n in Source Reader Choice Inspect Suggest; do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1
done
python3 experiments/expressions/omit/cases.py experiments/expressions cases
python3 omit.py experiments/expressions/omit/transfer/via.forms --offer trial
cat > make.py <<'PY'
from pathlib import Path
from omit import show
from forms import forms,translate
import assist
from copy import deepcopy
from subprocess import run
lo='experiments/expressions/omit/transfer'
def read(f): return [t for _,t in forms(Path(f).read_text())]
def parse(s):return next(forms(s))[1]
def emit(name,es):
    string=''.join(show(t)+'\n' for t in es)
    print(name,len(string),len(show(es[-1]))+1,len(show(es[-1][-1])),flush=True)
    Path(name+'.forms').write_text(string)
    return string.encode()
B=read(f'{lo}/ordinary.forms')
M=deepcopy(B)
M[-1][-1]=parse('(fn ((t X)) (chain guess guess guess guess (cross guess guess guess guess guess (cb t)) guess))')
emit('mask',M)
emit('base',B)
for mod in ['proposal','ordinary']:
    run(['lean','-j1','-EhasSorry','--run','Inspect.lean','mask.forms','trial/expanded.forms','trial/'+mod],check=True)
T=B[-1][-1][-1]
P,Q=T[-2:]
for n in ['other','reorder','binder','dup','open','deleted','replaced']:
    E=deepcopy(B)
    ctx=E[-1][2]
    t=E[-1][-1][-1]
    if n=='other': t[-2][-1][0]='other'
    if n=='reorder': ctx[-1],ctx[-4]=ctx[-4],ctx[-1]
    if n=='binder':ctx.append(['u','X'])
    if n=='dup':t[-1]=['chain','A',['c','t'],['a','t'],['e','t'],['symmetry','A',['a','t'],['c','t'],P],T]
    if n=='open':t[-1][-1]=parse('(symmetry A (d t) (e t) (symmetry A (e t) (d t) (ed t)))')
    if n=='deleted':t[-2]=parse('(chain A (a t) (b t) (c t) (ab t) (symmetry A (c t) (b t) (cb t)))')
    if n=='replaced':t[-2][-1]=parse('(symmetry A (b t) (c t) (symmetry A (c t) (b t) (cb t)))')
    raw=emit(n,E)
    assist.project(Path.cwd(),n,translate(raw))
PY
python3 make.py
python3 omit.py cases/loose-guess.forms --offer wide
cat > Match.lean <<'LEAN'
import Choice
open AuthorSource

def entries (path : String) : IO (List Entry) := do
  let some es := readFile (← IO.FS.readBinFile path)
    | throw (IO.userError s!"unreadable {path}")
  return es

def main (args : List String) : IO Unit := do
  let mask :: paths := args | throw (IO.userError "need mask")
  let ss ← entries mask
  for p in paths do
    let es ← entries p
    let t ← IO.monoNanosNow
    let mut pass := 0
    for _ in [:1000] do
      if changed ss es == none then pass := pass + 1
    IO.println s!"{p} {pass} {(← IO.monoNanosNow) - t}ns"
LEAN
lean -j1 -EhasSorry --run Match.lean mask.forms base.forms other.forms reorder.forms binder.forms dup.forms open.forms deleted.forms replaced.forms
for n in dup open; do
  lean -j1 -EhasSorry --run Inspect.lean mask.forms "$n.forms" "$n"
done
lean -j1 -EhasSorry --run Match.lean cases/change-guess.forms wide/expanded.forms cases/change.forms
lean -j1 -EhasSorry --run Match.lean base.forms base.forms other.forms reorder.forms binder.forms dup.forms open.forms deleted.forms replaced.forms
```
