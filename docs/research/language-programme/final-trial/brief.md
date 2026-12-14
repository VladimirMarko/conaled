# Can a late interpreter observe a retained packet binding?

[Trial #917](https://github.com/VladimirMarko/conaled/issues/917)
tests a tagless-final packet interface. Should authors use this to
supply new interpretations after the operations and programs have
been written? Users want to invent meanings and audit why they agree.
An experiment can specialize the library without committing a core
language. Retain both selections, capture avoidance, exact quotation,
order of substitution and execution through the existing compiler.

The candidate abstracts over an algebra of packet constructors while
leaving indices as typed first-order syntax. Uniformity asks that
algebra homomorphisms preserve a program. A certified interpretation
has maps to two separately written interpreters. Substitution uses
an algebra parameterized by later substitutions.

The private initial Trial.lean, SHA256 `cc92e20de41b29c859185e8ea880a594e9a3f9176ca6e23931dffbe7797f0457`,
builds and contains the frozen contract, retained and inlined clients
and equality of their packets. Use the prebuilt Trial module and
the unchanged sources at `851c7f99e8f6d405a574cdd4c09c53570fd71dae`
in Examples/{OpenPacket,PacketBinder,PacketVariant,PacketInteraction}.lean.
See docs/research/language-programme/interaction.md for the original
controls. Other work in the checkout is unrelated. Do not seek out
other independent author trials.

* Author. Add a genuinely new interpretation of the packet layer. It
  should distinguish Code.retained and Code.inlined after arbitrary
  well-typed substitutions. Explain its meaning, verify the distinction
  and test binding, both selections and an original capture control.
  Use the frozen final interface as supplied, without editing the source
  or dispatching on a reified tree. Save your Lean module as Late.lean.
  Compare author work with implementing this via another existing route.
* Contract. Challenge the guarantees. Test what is derivable, what
  uniformity excludes, what happens when a law is absent, and what
  observers are still unsupported. Provide a small checked discriminator.
* Alternative. Try a different interface or proof principle that
  could serve the same client. Test a discriminating case in Lean.
  Identify costs, opportunities and any loss relative to this design.

Work independently in your assigned private directory. Run the project
shell from the repository root with prebuilt modules. Import Trial and
use the supplied run script with the parent trial directory and path to
your module. No repository edits, rebuilds of shared modules, publication,
tracker writes, further delegation or reading other submissions. Keep
scratch files and first failures. Save your initial report.md for
publication. Include recommendation, strongest retention argument,
concrete concerns and consequences, smallest useful change, discriminating
checks, prior exposure and limitations. Record attempts and observed
effort, separating measured costs from risks. Cite exact sources and
hypotheses if making external claims. Write for readers without private
scratch files. Leave open questions explicit.
