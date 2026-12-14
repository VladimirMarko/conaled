# Alternatives for #931 — a numerical rule with exceptions

**Retain overlap as an optional experiment for authors who already have named
memberships.** Its strongest advantage is letting them check those exact
memberships against a matrix and reuse the existing comparison proof. Keep
matrix editing for arbitrary isolated pairs. For a relation given by a formula,
try checking that formula directly against the matrix before designing another
file syntax. A choice of groups can lose the reason for a pair and change how
an exception must be edited.

## A test in which the rule is the explanation

Use the shade model from `experiments/theory-files/paths.relations`. Compare
shade to itself. Start with equality, then allow neighbors in **both**
directions, then exclude only (1,1). The intended explanation is distance at
most a radius, subject to explicit exclusions. This assumes the order of
shade values means something. It would be a poor default for arbitrary
numbered carriers.

I generated 16 bits per matrix by iterating x then y over 0 through 3 and
writing `int(abs(x-y) <= radius and (x,y) not in exceptions)` in Python.
I independently wrote these three declarations for the pilot, in order.

```text
groups near shade shade a b c d / a b c d
groups near shade shade a b c d / a:b a:b:c b:c:d c:d
groups near shade shade a b c d / a:b a:c b:c:d c:d
```

I inserted each declaration before `program negative` in the matrix fixture,
leaving the existing comparisons intact. All three expansions matched the
corresponding matrix rows. The following counts describe the edits I made.

| Presentation | Setup for equality | Widen | Exclude (1,1) |
|---|---|---|---|
| Matrix | 16 bits | Flip six bits | Flip one bit |
| Groups by left value | Eight memberships in eight words | Change four right words, adding six memberships | Remove b from the second right word |
| Numerical rule | Define distance test, bounds, exception list and check against resolved cells | Change radius from 0 to 1 | Add (1,1) to empty list |

`scripts/Overlap.lean diff` reported exactly the six ordered adjacent pairs
added and only (1,1) removed. The group edit here exploits a specific
factorization. I also expanded the following first line to the **same**
widened matrix, then tried dropping a from the second right word.

```text
groups near shade shade a a:b b:c c / a a:b b:c c
groups near shade shade a a:b b:c c / a b b:c c
```

The only change reported was `near - 0 1`. Pair (1,1) still shares b.
Deleting both labels there would also remove (2,1). Indeed deleting
memberships alone cannot make the desired edit in this cover. Each of the
two shared labels is the sole witness for both off-diagonal pairs in its
two-by-two square. Removing it at either endpoint of (1,1) loses one of
those pairs. This is an editing constraint, with a demonstrated remedy in
the first cover. `Examples/OverlapGrid.lean` already gives the general
row-based encoding in `Groups.ofRelation` and `shares_iff`. It recovers
the relation but cannot infer which cover was intended.

## Replay and reproduction

For each group file G use the project shell and existing pilot build.

```sh
lake env lean --run scripts/Overlap.lean "$G" expand negative
lake env lean --run scripts/Overlap.lean "$G" diff "$NEXT" negative
lake env lean --run scripts/Overlap.lean "$G" emit "$M" near negative 2 2 2 2 > Pilot.lean
lake env lean -EhasSorry Pilot.lean
```

Use the next edit for NEXT and the corresponding matrix file for M.
I ran the emit and replay steps on the widened and excluded cases. Both
passed, with `.success 1 1` followed by `.counter 1 1`. Reflection takes
the still allowed (2,2) to the newly excluded (1,1).

For the numerical check I isolated the same direct request in this smaller
matrix file. For the exception change the sixth bit to zero.

```text
op reflect 1
models
model shade 4
limit 4 4 4 4
reflect 3 2 1 0
relate near shade shade 1 1 0 0 1 1 1 0 0 1 1 1 0 0 1 1
program negative
let x reflect:v
return x
```

Run `lake env lean --run scripts/Relations.lean "$M" emit near negative 2 2 2 2 > Rule.lean`
with this smaller file, using `refute` for the exclusion. Append the following
Lean source, replacing `[]` with `[(1,1)]` for the exclusion, then run
`lake env lean -EhasSorry Rule.lean`.

```lean
def radius : Nat := 1
def exceptions : List (Fin 4 × Fin 4) := []
def conforms : Bool :=
  match request source "near" "negative" ⟨2,2,2,2⟩ with
  | .error _ => false
  | .ok q =>
    match q.path with
    | .through .. => false
    | .direct cells =>
      decide (q.left.name = "shade" ∧ q.right.name = "shade" ∧
        q.left.n = 3 ∧ q.right.n = 3 ∧
        ∀ x y : Fin 4, (cells[x.val * 4 + y.val]?.getD 0 = 1 ↔
          x.val ≤ y.val + radius ∧ y.val ≤ x.val + radius ∧
          (x,y) ∉ exceptions))
theorem agreement : conforms = true := by decide +kernel
```

Both replays passed with the same claims as the pilot. Keeping the widened
matrix and changing just the Lean exception list rejected `agreement` at
kernel reduction. The error gave no cell location. The generated matrix
diagnostic for the actual exception identified `reflect failed at 2 ~ 2: 1 !~ 1`.

The Lean definitions above are the authored rule. Lean checks the generated
matrix by comparing every resolved cell using inequalities. It certifies
neither the Python text nor an external rule file. This is a concrete
check for one dimension and one direct request, with separate agreement
and `Verified` results. Generalizing it costs work on dimensions, resolution,
evidence packaging and diagnostics. An out-of-range exception is excluded by
`Fin 4`, but an in-range exclusion outside the band can silently do nothing.

By comparison `Examples/OverlapSource.lean` provides `Certificate` for the
authored rows and the verified matrix claim together. The label intersection
explains membership via `Groups.edge_iff`. A successful comparison need not
carry the same explanation forward. In the widened row cover (2,2) shares
only c and its reflected output shares only b. A client requiring a stable
reason would need a stronger law. Keep `requestRows` and
`Query.Checks` for route clients. A formula describing only
the composed endpoint relation cannot ensure both primitive laws and a
jointly legal middle input as required by `Path.Laws` and `Path.Bridge`.

## Next decision and limits

Test a held-out edit where the author must keep the original three named
squares for explanation and exclude (1,1). Compare refactoring groups with
one explicit veto over their union. Require the exact one-cell diff,
a replay tied to the authored edit and identification of both suppressed
reasons. Try removing the veto and checking recovery. A veto changes the
meaning of sharing, so the present `edge_iff` would apply only before the
veto. Defer that cost until a client needs both observations.

I had the brief, the original guide including its earlier alternative summary,
and the pilot sources and tests. I had no prior role in this pilot and read
no other current assessments. This was a bounded single-agent probe at
local trial `d0e6ac7b` over `718749a2`, Lean 4.35.0, using existing builds.
I inspected the route contracts and exercised direct requests. No new route
test, general proof for numerical rules, full audit, timing comparison or
independent author measurement was performed. Model configuration and token
attribution were unavailable for this comparison.
