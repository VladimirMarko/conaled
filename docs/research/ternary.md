# How many edits expose a hidden contribution?

At a fixed starting index and starting sum a, report the absolute
index where the sum first reaches the threshold, or the end. A hit
at the end looks like no hit. Count one command per position
assignment or threshold request, with the current observation free.
Compare two inputs of the same length after the same commands.
Both the original entries and assignments must be −1, 0 or 1.
Thresholds remain arbitrary integers.

With m entries remaining, **m−1 commands suffice** for any pair that
can ever be distinguished. Subtraction stops at zero. If the initial
requests agree, the exact worst case for m ≥ 3 is

    floor((m−2)/2) + 2.

The two formulas agree at m = 3 and m = 4. Equal requests give
a strictly smaller bound from m = 5 onward. For m = 2 both
bounds are one. At m = 1 everything observable is
already visible. At m = 0 every observation agrees. These bounds
concern the shortest witness for a pair with both inputs known.
They do not price finding the pair, the observation engine or the
number of different trials needed to identify a hidden input.

## What survives future edits

Keep the [unrestricted index view](index-view.md) of contributions.
Retain all but the last two entries, the positive part of the
penultimate entry if present, and nothing from the last. For the
current request subtract a and clip to [0,m]. Each proper prefix
of length j has maximum partial sum between zero and j. Thus the
clipping preserves the comparison with every proper prefix maximum.
The contribution view determines these maxima and stays equal after
common assignments. Common requests reset both residuals. Together
these observations prove sufficiency through every history.

Conversely, assigning one to the first j entries for j < m makes
the maximum exactly j, whatever was there before. Without another
request, the reported index is within those j steps precisely when
the residual is at most j. These tests recover the entire clipped
level, including immediate success. The largest uses m−1 writes.

## Recover the entries with fewer writes

A threshold request tests any proper prefix maximum. Equal indices
for all thresholds imply equal maxima. Recover entries in order.
Suppose the first j contributions already agree. Write one into
the last ⌈j/2⌉ of those j positions. A walk with steps at least −1
can finish at most ⌊j/2⌋ below its maximum on the untouched part.
The new slope therefore ends at a shared maximum H.

* If j+1 is proper, the next maximum is H plus the positive part
  of entry j (zero-based). One request suffices to distinguish
  different positive parts.
* If j+2 is proper, assign one to entry j+1. The maximum through
  j+2 is H plus entry j plus one. This is at least H. A request
  can now see even the difference between zero and −1.

The first case needs at most ⌈(m−2)/2⌉ + 1 commands, the second at
most ⌈(m−3)/2⌉ + 2. The larger gives the equal-level bound. The
[proof](../../Applications/Resources/Ternary.lean) uses the
unrestricted prefix test and stability of the view. In the
unrestricted experiment a single large pulse could raise a deep
dip. Here the restriction on each write is essential.

## Sharpness

Take all zeros and initial residuals m−1 and m for m ≥ 2. A new
threshold permanently erases the difference. Otherwise each
assignment adds at most one unit of positive mass. Until m−1
writes neither walk can stop before the end. Filling the first
m−1 positions with ones separates them.

For equal requests take m = j+3. Start with j negative ones, then
zero in one input and −1 in the other, then two negative ones.
Set the threshold to a. A request is necessary to leave the
start. Writing the differing entry erases the difference. Until
then the two walks share the first j positions and neither can
rise at the next position. The only remaining proper prefix has
length j+2 and starts with sum at most −j−1. Each write adds at
most two. With at most ⌈j/2⌉ writes this sum is still nonpositive,
so the proper maxima agree. A request and at least ⌈j/2⌉ + 1 writes
are necessary. The recovery construction attains this. For length
two use zero versus one in the first position and change the
initially immediate threshold to a+1.

## Replay

The [examples](../../Examples/Ternary.lean) prove both lower bounds
against arbitrary legal histories. The executable probes replay
the two separating sequences at ten lengths, starting at index
zero with a = 0.

```sh
direnv exec . lake build Examples.Ternary
printf 'import Examples.Ternary\n#eval Resources.SignedHit.Ternary.display\n' | direnv exec . lake env lean --stdin
```

Read m, then command count and two indices for unequal requests,
then the same triple for the equal-request dip. For example at
511 the two counts are 510 and 256. Both witnesses return indices
510 and 511.

The driver also checks the same dip with unrestricted assignments.
Put j+1 in position j+1 and request 1. The sum just before the
last entry becomes 1 in one walk and 0 in the other. This recovers
the same two indices in two commands even at length 511.
