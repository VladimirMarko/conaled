# Maintaining a word library through two releases

For #1345, keep the operation laws in the library and the choice of
composition visible in the client. Publish a small signature index with
import locations. Check any displayed argument conventions against the
installed laws. There is no evidence here to prefer a particular syntax
or to make search a condition of ordinary compilation.

## What changed

The [base](../../experiments/expressions/relay/base/Parts.lean) uses
[finite word summaries](language-programme/roles.md). A window remembers
its contiguous subwords. All misses map to zero. Concatenation descends
to this semigroup because a word containing a missing factor cannot occur.
The scope operation `frame` binds a saved summary to a child and prefixes
the saved summary to the child's answer. The equivalent ordinary expression
is `carry s saved (k saved)`. No new binding constructor is needed.

After both starting programs ran and their agreement checked, I froze the
[base and protocol](../../experiments/expressions/relay/freeze). A separate
setter supplied [library changes](../../experiments/expressions/relay/library),
two caller requests and [independent observations](../../experiments/expressions/relay/intent).
I maintained the library and integration proofs. Fresh callers took over
the two author files at each release. Another group joined at the second
release for a mathematical proof. This isolates caller work from designing
and performing the migration.

| Version | Saved word t | Required result on x and y | Change behind lower |
|---|---|---|---|
| [Base](../../experiments/expressions/relay/base/Start.lean) | x | t ++ F(t) ++ G(y) | Written order |
| [First](../../experiments/expressions/relay/one/Law.lean) | y ++ x | t ++ F(G(t)) ++ t | Same |
| [Second](../../experiments/expressions/relay/two/Law.lean) | x ++ y | t ++ t ++ G(F(t)) | Reversed |

Each route theorem quantifies over the window, words and arbitrary child
functions on words and summaries that agree on projections. First establish
the saved word, then apply the frame law and both child laws inside its
binder. The direct client and the emitted Forms definition agree on every
summary by reduction. An additional [source check](../../experiments/expressions/relay/check.py)
pins the required operation names, placement and argument order. Definitional
equality alone would miss a name change when both aliases reverse.
This exact source check deliberately rejects even harmless reformatting of
the body. The selected mathematical witnesses are checked separately.

* [First library](../../experiments/expressions/relay/one/Parts.lean).
  Strengthen the frame law to accept a saved value with a proof of its
  projection. Derive the old statement by reflexivity on that argument.
  Replace the reversal proof by the forward law with exchanged arguments.
  No caller of the old theorem changes.
* [Second library](../../experiments/expressions/relay/two/Parts.lean).
  Change the definition behind lower and wrap the cell. This tests a
  source representation boundary, with no claimed runtime layout change.
  `observe` exposes the old cell and `unbox` supplies a compatibility
  projection. An old printer's constructor match fails on `Shelf.Part.zero`.
  [Print](../../experiments/expressions/relay/two/Print.lean) changes
  one match and migrates two calls from deprecated `beta` to `suffix`.
  The [archive](../../experiments/expressions/relay/base/Archive.lean)
  still builds with a warning. The [journal](../../experiments/expressions/relay/base/Journal.lean)
  still builds on the smaller interface. Source compatibility presumes
  deprecation warnings are allowed. The new import
  [Frames](../../experiments/expressions/relay/two/Frames.lean) restores
  the stronger theorem for clients that select it. The basic theorem now
  proves the stronger one by substitution. Adding the import cannot restore
  the old argument convention.

## What the tests distinguish

The executable fixes F to prepend 0 and G to append 1. A wrong call
exchanging them is well typed. [Control](../../experiments/expressions/relay/two/Control.lean)
proves it passes **every** such executable comparison and exhibits two
constant handlers separating the routes. Reversing a concatenation has
a different failure condition. The stale rule agrees exactly for commuting
words or two misses. One successful sample therefore cannot authorize an
old rule. The concrete runs include both a blind and a distinguishing input
per release. The distinguishing answers are 10010110 and 01010011
respectively. The independent string check compares both printed lists,
ignoring pretty-printer whitespace. The program expects binary inputs.
These cases make no parser claim.

A separate [cancellation problem](../../experiments/expressions/relay/proof/Goal.in)
asks when observing x followed by x and u determines that u equals v.
Choose the window x ++ x ++ v, and require the observation to equal that
whole window's projection. Apply the strengthened frame law at a supplied
saved part. [Exact reflection in one window](../../experiments/expressions/roles/General.lean)
recovers word equality. Cancel x twice in lists. No cancellation law on
arbitrary cells is needed. The [old attempt](../../experiments/expressions/relay/proof/Failed.in)
uses a theorem for a literal projection where an equal local part is
required. The strengthened theorem is required by witness selection.
Substitution would also suffice mathematically.

## Maintenance observations

Eight fresh author contexts, four per release, received the same
[guide](../../experiments/expressions/relay/guide), current starter pair and
[one](../../experiments/expressions/relay/one/request) or
[two](../../experiments/expressions/relay/two/request) request. Each received
one generated reference. The second group started with the first group's
accepted files. Up to three submissions and two alias lookups were available
to each. The same submission checked both languages and ran one probe.
All eight passed on the first attempt with no extra lookup. All four
final files per language per release were byte-identical, so the repository
retains one copy each. Both languages needed one expression edit per release.
There were no caller proofs to repeat in the two author files.

| Aid | UTF-8 bytes per release | Basis for reading the order |
|---|---:|---|
| Role names | 100 | Position of first and second |
| Short description | 96 | Projected concatenation in words |
| Equation | 96 | Image of the two projections |
| Example | 136 | 0 and 1 in window 010, where both orders survive |

The global promise of one of two orders makes the example informative.
Names require trusting the role convention. Only the equation directly
supplies a reusable mathematical statement. [Generation](../../experiments/expressions/relay/guide.py)
checks both possible types of each supplied projection lemma, accepting
only one successful application. That costs four Lean probes per release
plus two for the unsupported frame control. Absence of a recognized proof
gives no answer. This needs two registered name associations, a theorem
naming convention and hand-written rendering templates. It assumes the
aliases in the pinned files. It supplies no general alias discovery.
Unlike the earlier type-only comparison, each group could recover order.
A separately authored explanation versus a synthesized one remains for
#1326. This uses the composition and residual assistance questions of
#1320 on a unary mathematical scope. It leaves Draw extension and arbitrary
saved stack execution to that study.

The common guide costs 1544 bytes. The requests cost 289 and 296.
Starting direct/Forms sources cost 231/374 then 243/386. Thus the first
bundle is 2438 bytes plus the aid and the second 2469 plus the aid.
These are supplied bytes, excluding tool output, system context and rereads.
The callers reported Lean familiarity and used the Forms template. Some
reported inherited project context. One caller per condition, joint
solution of both syntaxes and easy examples cannot establish equal difficulty.

All eight callers and three proof authors ran serially on Captiva with
Lean 4.35.0. Each request specified a fresh context without the parent
transcript and a six-minute limit. Model and reasoning settings were
inherited, with no per-trial override. The repository default was
GPT-6.3 Astra. Actual model builds, reasoning effort, other sampling
settings, training exposure, token counts and elapsed times are
unavailable. There was no separate numeric token limit. The assigned
files and commands defined the available project help.

Three further fresh contexts each had three checks and one lookup of
the same [six signatures](../../experiments/expressions/relay/proof/index).
The starter omitted the import and all three proof steps. Each used the
index once, found Frames and passed on the first submission.

| Condition | Additional evidence | Submission bytes |
|---|---|---:|
| [Fresh goal](../../experiments/expressions/relay/proof/Clean.lean) | None | 871 |
| [Repair](../../experiments/expressions/relay/proof/Repair.lean) | 620 bytes of prior failure diagnostics | 824 |
| [Guided](../../experiments/expressions/relay/proof/Guided.lean) | One optional residual query used | 878 |

Common material was 1615 bytes of instructions, 556 of starter and 962
of index. The query tries a preselected import and Lean search on the
three actual obligations. It supplied both local applications verbatim
and failed at the equivalence. All three authors supplied the cancellation
argument. The query saves spelling, with no observed reduction in attempts.
The setup already disclosed the two intermediate statements and the
kind of law wanted. The index narrowed discovery to one new library lemma.
The trial supplied the proof strategy.

The library changed by 8 added and 2 removed lines in the first release,
then 23 added and 17 removed in Parts plus the new Frames file. Integration
still required one general proof and one direct comparison per version.
The shared harness includes 1581 bytes of aid generation, 780 of submission
script, 454 of proof tool and 186 of index declarations. Eight paired
submissions compiled 16 client modules and ran eight probes. The three
proof authors checked three full proofs. Clean replay separately rebuilds
each version, including unchanged clients, and audits 10, 7 and 9 module
occurrences plus one per proof solution. It reuses the three earlier
mathematical imports after the base build. No cache savings or time
estimates are inferred. Prefer the small index while keeping the laws
available for universal checks. This cohort alone gives no reason to
expand the language.

## Replay

Run `bash experiments/expressions/relay/replay.sh` in the development shell.
The first line prints an evidence directory. Under it, enter
`one/names`, `two/equation` or the other generated conditions and follow
`guide` with `bash ../submit`. For the proof exercise use `proof/starter`
and `bash ../tool index`, `bash ../tool suggest` and `bash ../tool check`.
The original starter and the partial query intentionally fail.
The replay checks the accepted files, failure diagnostics and printed proof
dependencies. It does not rerun the authors.
