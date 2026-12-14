# Can one author define a language and run it?

What should we build next for #900? Test this proposal. An author
defines a little language, two interpretations, an observation and an
argument for preservation in one project. The same development should
supply a runnable program and evidence for a separate reviewer. Use
a small typed language for functions, user-defined types and proofs
with ordinary libraries for descriptions, models, maps, preservation
and compilation. Try to avoid adding a special operation to the core
unless we can exhibit the obstruction it would remove.

Vladimir wants first-class model construction. He wants authors free
to invent new meanings of model and language, including mathematics
we have not anticipated. He distinguishes semantics from implementation
choices. A suggested optimization must be safe to ignore if it is ever
offered. There is no requirement for hints. More than one language and
a less elegant first iteration are possible. A Lean backend is a long-term
goal. A checked categorical path to an executable has nearer value.

## Candidate task

An author devises a language of **changes to a document**. Supply
primitive edits, composition, a locally scoped change and at least
one law. Choose a representation and an observation. Give a second
implementation and a map or translation. At least one representation
distinction must disappear under observation. Provide a small executable
and an argument ensuring the chosen observations agree for arbitrary
legal inputs. Show an incorrect change escaping a sample. Name the
inputs and assumptions of the argument. If the scope rule requires a
separate binder or a richer observation, spell out the alternative.
A concrete version or an equally discriminating replacement is welcome.

One candidate uses functions abstracted over allowed operations,
instantiated at two different meanings. Another makes edits inspectable
data and assigns their meaning by recursion. The implementation could
use the existing expression reader, a different frontend or direct Lean
as a comparison. Challenge whether those are even the relevant choices.
Which author work must change if the language changes? What authoring
capability would warrant choosing a new language over the alternatives?

This is a planning exercise. Give enough detail to distinguish
alternatives on one complete example and identify what could refute
your recommendation. No general syntax, backend, choice of models,
theory of binding or migration has been approved. An independent
later trial will ask for an extension, withheld during setup.

## Independent questions

1. Contract and foundations. Is the observation precise enough?
   Which laws, coherence or parametricity would the proposed encodings
   require, and which can be derived? Test one needed assumption.
2. Author experience and compilation. Follow a change from source
   through proof and a categorical target. Identify the first obstacle
   and which parts need independent checks. Show what the author edits.
3. Alternatives and generality. Try an organization with materially
   different commitments, drawing on another language tradition if
   appropriate. Identify something an author could invent there that
   would be costly or impossible here and conversely.

These questions target distinct risks. A simulation can preserve the
wrong observations, an elegant encoding can bury the work in the host
and a convenient vocabulary can exclude another mathematical setting.

Inspect the [resource survey](../../language-resources.md),
[programme](../README.md), [language direction](../../../language-direction.md)
and relevant sources. In particular examine where the last
[comparison](../next.md), [branching](../histories.md),
[model](../five.md) and [binding](../probes.md) results transfer
or stop. Range beyond open issues. Separate what has been checked from
a paper example and from speculation. Record prior exposure, evidence,
the strongest reason to keep the proposal, limitations, the smallest
useful alternative and a discriminating test. State what would change
your judgment. Work independently until reports are saved.

## Ground rules

Use the pinned repository revision `c386cec0a66f43fcaa95d823e5df9b8d76c5b772`. This includes the selector work under review. The relative links in
this brief are from `docs/research/language-programme/workflow-trial/`.
There are no required uncommitted inputs. Preserve existing clients
and keep semantics independent of any optional compiler preferences.
The present expression reader checks elaborated functions with Lean.
It has no general user-defined inductive declaration. The finite reader
has explicit vocabulary and rows, and the selector checks cover a
restricted family. Which of these limitations matters here?

Read code and work examples on paper. No checkout edits, builds,
delegation or tracker changes. Save your initial Markdown report as
`contract.md`, `use.md` or `alternatives.md` in your assigned private
directory. The coordinator will collect the reports here. Link sources
for external claims, preserve their exact hypotheses, and identify any
build or proof still needed. Keep claims about derivability separate
from the ergonomics of writing a proof. Treat the exact scenario and
choice of language as proposals. We want a usable first iteration
without sacrificing room for very different future clients.
