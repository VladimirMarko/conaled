# #1099 · Protecting a particular argument across edits

**Keep explicit arguments and the ordinary route. Trial an optional, separately reviewed selection for edits.** The strongest case is a reviewer who wants to preserve one witness across later revisions while allowing another step to change. The first installation still needs a human decision. A generated selection from that installation can detect future drift even if the first choice was wrong. For a new inferred endpoint that I can spell directly, I would spend the keystrokes on the argument first.

I inspected tree `5b5a74ecd6157e74e56b1276267d90e6054f5775`. Paths below for experiments start at `experiments/expressions`. The transfer and Lean timings come from `docs/research/language-programme/omit`, particularly `transfer/assessment.md`. My additional checks use only Python.

## The task I would give an author

Maintain `across` for a caller supplying two proofs of the same equation. The established interface puts the intended witness in parameter 9, presently named cb. In the first leg of the chain the caller wants exactly that parameter applied to the enclosing t. Keep the second leg open to refactoring. Show the reviewer the selected call with the signature of cross and its definition. Its sixth parameter proves z = y and the definition uses symmetry. The role name reverse alone left that direction unclear to the transfer author.

A possible review display doubles as a costed request for this one revision.

```text
(at across (fn 1) (chain () 5) (cross () 6) ((param 9 cb) (local 1 t)))
```

Read one-based positions, counting theorem parameters separately from the one local lambda binder. Follow the ordinary application spine, resolving chain to the imported constant and cross to this file's declaration. Empty vectors mean exactly zero universe arguments. The final term specifies both originating bindings. Ordinals and labels together deliberately require review on renaming or reordering. This is illustrative notation for already fixed name ownership, no implemented checker or general transport. Store the old revision and the approved request independently of producer output. Show labels and locations for diagnosis. Resolve the bindings again after transport.

## What I would pay

Normalized ASCII bytes include line endings. The last column adds that 72-byte line, counting 9 words under the existing counter. It excludes metadata, edit evidence, checker implementation and review time. Full new references cost 674 bytes each. A pre-existing reference may cost zero new input.

| Whole transfer file | Source | With new full reference | With request |
|---|---:|---:|---:|
| Ordinary | 674 | 1348 | 746 |
| Individual guesses | 686 | 1360 | 758 |
| Positional | 734 | 1408 | 806 |
| Labelled | 789 | 1463 | 861 |

The two omission patterns cost 111 bytes together, 58 if join is available. In *all four* the selected witness is already written. The request saves 602 bytes compared with supplying a second new file and buys independent protection against later source changes. The ordinary author who needs only faithful compilation has no reason to write the request. The labelled source adds six retained explicit roles to the twelve inferred slots in the diagnostic map. The actual proof still has to be inspected. A reviewer selecting a generated row might type nothing but must verify the binding, scope, leg, operation and argument, and authorize any later change of origin. Retain only those selected observations plus the revision and links if this is the only independent intent claim. Retain the whole expansion separately for existing correspondence checks.

Now try a **genuine inference choice**. In `reuse/changed.forms:49–55` the sixth argument of treeUnique is a function of l and m. Slots 2 and 4 of its chain can be reconstructed via afterMap. The checked explicit choice uses nested applications. I regenerated the cases. All guesses here cost 272 body bytes, restoring both endpoints takes 307, and fully explicit takes 324. Two separate requests in similar notation take 147 more bytes.

```text
(at change (treeUnique () 6) (fn 2) (chain () 2) (v (w (forkOf X l m))))
(at change (treeUnique () 6) (fn 2) (chain () 4) (g (v (w l)) (v (w m))))
```

Even before spelling binder origins, 272 + 147 exceeds 324. A check that reports the afterMap mismatch still needs the 35-byte source repair unless the requirement also **directs** elaboration. The latter introduces a new producer and needs independent verification. For diagnosis show both endpoint differences at the same call and offer a local replacement retaining guesses 1 and 3. Do not revise the common join pattern. See `omit/compare.py:44–45,61–65` and the checked conversion case in `docs/research/language-programme/reuse/README.md`.

## Edits and repair

I paired changes in `omit/transfer/{ordinary,via}.forms`, using the edited ordinary file as a stand-in for expansion. The current Python draft checker and translator accepted each pair at their respective stages. I ran `omit.differences` against the old ordinary file. Its results below are diagnostic evidence only. The function is called after a reference failure and never decides acceptance (`omit/omit.py:85–103,154–159`).

* Replace cb by other in the first meet. The existing message correctly gives 18:14, meet argument 6, reverse, and both terms. Replace **one identifier** in place, saving three bytes. A prompt to expand the call is needless here. The original transfer already established both Lean builds succeed on the wrong choice.
* Exchange the cb and other declarations without changing the body. File sizes stay fixed and **no local difference is reported**. The application still says cb t. Its resolved pair of de Bruijn indices changes from (4,0) to (1,0). The full parsed reference would reject the changed parameters. A text-only check of the chosen argument would silently pass. Show “across, first cross, argument 6 expects parameter 9 cb. Parameter 9 is now other. cb is parameter 12.” Restore the two bindings or request an explicit decision about whether to preserve the old calling convention or the moved binder. Merely replacing cb by other preserves the slot while changing the named witness.
* Add another X binder **after** t and the matching result quantifier. Both sources grow 12 bytes. No local difference appears, but the indices become (5,1). If the edit explicitly carries the old t and cb, recompute both indices and recheck the selected term. A frozen integer pair would reject this change. The display needs a one-digit update from fn 1 to fn 2. Without a binding link ask again.
* Let P and Q be the two original crossing calls. Replace Q by `((fn ((extra (Equal A (a t) (c t)))) Q) P)`. This duplicates P while the old path still succeeds. The ordinary and labelled files grow 81 and 84 bytes. The diagnostic reports the whole next argument at 17:5. A selection UI should instead enumerate the two paths through chain 5 and chain 6 / application 1, with the latter marked as the unused argument in this control. Preserving the first by a recorded insertion is reasonable. Inferring survival from the new proof alone is unsafe. Explicitly choosing the second needs a changed path, 82 bytes in the example spelling with `(apply 1)`. If the selected call disappears, report a retired selection and require acknowledgment or a fresh destination before claiming preservation. Never silently drop the requirement.
* Replace only ed t by `(symmetry A (d t) (e t) (symmetry A (e t) (d t) (ed t)))`. Both files grow 50 bytes. The diagnostic flags the other meet at 19:13. The first selection permits this independent refactor, useful when the contract concerns only cb. A caller who specified the second proof too would miss an exact-tree change. Even fixing both call sites cannot freeze the implementation of cross or prove its intended use of symmetry. Select that body too, or keep complete comparison when the entire derivation matters.

The last four edits were syntax probes. Their Lean behavior and any extraction of the extra lambda remain untested here.

## Where the boundary falls

Keep the general draft and installed-body checks even with just one requirement. `omit/verify.py:33–69` checks this source against its draft. `reuse/Choice.lean:75–85` and `reuse/Inspect.lean:9–25,54–60` already compare the full expansion with each supplied snapshot and establish equality of projected written proofs under the successful checks. Derive consistency of a deterministic selection on those projections by equality, then compare to the independent requirement. That last comparison and its transport still need implementation and tests. `--reference` additionally checks exact parsed entries including names. A reviewer accepting a generated baseline can inherit a mistake in the original expansion. An independently written second derivation need not share it. Record which guarantee is offered. Keep ordinary source available without this protocol.

* For #1012 and #1037, retain the edit operation. Identical final parses can leave the old occurrence at byte 4 or 6 (`docs/research/text-replacement.md`). In `Examples/ScopedSites.lean`, Edits.indices gives the second free use two descendants. Edits.erased gives none. These results justify offering origins for an evidenced substitution. The bound t, arbitrary application path and dependent retyping need separate treatment.
* Retain occurrence and head identity before expansion as in #1049. The entry inspector checks five direct constants and cannot check an interior call (`docs/research/language-programme/projects/entries.md`). The ordinary resolver has a fixed level table (`correspondence/Source.lean:17`). For #1077 exercise the separate universe experiment's viaLift at (0,0) and (0,1) and reversed nested vectors. Display exact ordered levels on the occurrence when selected. The empty vectors in this transfer alone exercise no such discrimination.

## Reproduction and limits

From the repository root, use a private temporary directory. Run the following in one shell. The Python probe deliberately handles one well-formed, ungrouped source shape only. It knows nothing about edit history, resolved constants or installed levels.

```sh
r=5b5a74ecd6157e74e56b1276267d90e6054f5775
tmp=$(mktemp -d)
git archive "$r" scripts/forms.py experiments/expressions/{omit,reuse,semigroups,finite} | tar -x -C "$tmp"
cd "$tmp"
e=experiments/expressions
export PYTHONPATH="$PWD/scripts:$PWD/$e/reuse:$PWD/$e/omit"
python3 "$e/omit/cases.py" "$e" cases
python3 - <<'PY'
from pathlib import Path
from timeit import repeat
from omit import show,draft,check,differences
from forms import forms,translate
d=Path('experiments/expressions/omit/transfer')
ref=d/'ordinary.forms'
txt=ref.read_text()
via=(d/'via.forms').read_text()
def size(t): return sum(len(show(x))+1 for _,x in forms(t))
def check_source(t):
    s=''.join(show(e)+'\n' for e in draft(t))
    sites=check(t,s)
    translate(b'(use guess)\n'+s.encode())
    return sites
def selected(t):
    e,=[x for _,x in forms(t) if x[:2]==['prove','across']]
    b=e[4]
    return (b[0]=='fn' and len(b[1])==1 and b[2][0]=='chain'
        and b[2][5][0]=='cross' and b[2][5][6]==['cb','t']
        and e[2][8][0]=='cb' and b[1][0][0]=='t')
def swap(t):
    return t.replace('(cb (all','(old (all').replace('(other (all','(cb (all').replace('(old (all','(other (all')
def add(t):
    return t.replace('(all ((s X)) (Equal A (a s) (e s)))','(all ((s X) (v X)) (Equal A (a s) (e s)))').replace('(fn ((t X))','(fn ((t X) (u X))')
def duplicate(t):
    body=list(forms(t))[-1][1][4][2]
    p,q=(body[5],body[6]) if body[0]=='chain' else (body[2][1],body[3][1])
    return t.replace(show(q),'((fn ((extra (Equal A (a t) (c t)))) '+show(q)+') '+show(p)+')')
def unchecked(t):
    return t.replace('(ed t)','(symmetry A (d t) (e t) (symmetry A (e t) (d t) (ed t)))')
for f in [lambda t:t,lambda t:t.replace('(cb t)','(other t)'),swap,add,duplicate,unchecked]:
    t,v=f(txt),f(via)
    z=Path('edited.forms')
    z.write_text(t)
    translate(t.encode())
    print(size(t),size(v),selected(t),repr(differences(check_source(v),z,ref)))
for name in ['loose-guess','change-guess','change']:
    print(name,len(show(list(forms(Path('cases/'+name+'.forms').read_text()))[-1][1][4])))
print(repeat(lambda:check_source(via),number=1000,repeat=5))
print(repeat(lambda:selected(txt),number=1000,repeat=5))
PY
```

Across two runs of five batches of 1,000 warm calls I measured 0.763–0.829 ms per draft, check and translation of via and 0.100–0.113 ms per parse and hard-coded source predicate on ordinary. These are different tasks. Neither measures a complete requirement checker. Earlier recorded repaired offer time was 15.250 s, about 10.38 s in the two inspections together. No timing advantage over full comparison has been established. A useful next trial would freeze these edits and measure initial review, incorrect acceptances, re-selection prompts and actual repair time separately on an unfamiliar proof.

I saw the shared brief, issue, inherited project coordination and published earlier assessments, with no known prior authorship of this design. I read no peer drafts for #1099. No new Lean runs, shared builds or fresh-author measurements.
