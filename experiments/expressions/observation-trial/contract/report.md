# Setter assessment of the observation change

Retain the expression route for this class of updates and direct Lean for
independent specification and checking. No additional export is justified by
the two new operations. I have no evidence yet about author cost or success.

The private event discards the oldest bit if present and appends red. The
public event appends red followed by blue. Deleting before appending matters
on empty input. The order red then blue produces red, red, blue. Blue then
red produces blue, red. Appending another blue event to each input retains
the distinction and gives histories with the same final event, event counts
and public projection. Both can return the same bit. The two update cases
and the order and separation controls in Reference.lean check this against
the list operations and the common left fold in ChangeTrial.project.

The reader can already use the deletion command from Examples/QueueLibrary.
I emitted a private probe after Expanded.forms and checked just the emitted
suffix against the supplied imports. Feasible.lean proves both operations
agree with the independent list specification for every incoming word.
The public case uses append associativity. Direct Lean can state the target
on lists immediately. The reader depends on exported names and an external
translation. Neither cost is captured by counting update definitions alone.

The relation proof can quantify over both updates from the outset. The
formation cases are return, two events, failure, choice and sequencing.
Only the two event cases need their respective closure premises. The
existing branch and compose proofs cover choice and sequencing. This is
a reading of Expanded.forms and Contract.Wanted, not a trial submission.
Contract.exact_runs recovers ordered successes with their bits given that
proof. It does not identify the prescribed updates. Negative.lean checks
that practice passes the same separation test while getting both empty
cases wrong. Keep independent universal update comparisons mandatory.

This change tests use of a previously unused operation in the baseline
expressions and a new order-sensitive observation. It cannot establish
that the author can invent a new induction argument, inspect an arbitrary
word through the reader, change the grammar or avoid the translation trust
boundary. A small next test would ask fresh authors to prove one extra
law directly about the observation, such as invariance of the private
update under changing the oldest bit of a nonempty word. First check
how to express that premise with the frozen vocabulary. No such test ran.

## Record

On 2026-12-14 UTC the first recorded setup time was 11:26:57 after reading
the handoff. I read the frozen protocol, baseline, reader, relevant public
passages of histories, scoped and observation and the library definitions
at b4266afd. I had ambient unrelated coordination messages and no author
attempts, assistance or previous participation known to me in this trial.
Selection and writing followed the 11:27:23 source check. The first Lean
check at 11:27:42–44 left a definitional equality after append associativity
(first.lean and first.log). Adding rfl closed it. Reference and both probe
comparisons passed by 11:27:58. The negative control passed by 11:28:12.
These are elapsed clock markers including reading and editing. Separate
CPU, memory, translation and cold replay times and model configuration
were unavailable to this assessment. I used the project shell, pinned Lean
4.35.0, existing imports, -j1 and -EhasSorry with default limits. There
was no library rebuild, full audit, inspection of either arm or change
to the baseline. The coordinator owns acceptance and cross-checking.
