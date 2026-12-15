# Resuming an exact decision

Keep the existing small project entry for the first trial. Preserve
the full indexed parser as an independently usable library value.
The distinction matters when a caller wants to continue a parse.

All three independent assessments of the [brief](brief.md) completed.
They inspected the same parser library and the five development drafts
listed in the manifest. The assessments propose several routes to proofs.
Only the specific pilot claims below have been checked for this decision.

* The [contract assessment](contract.md) calls for observations at the
  depth of each replacement and for all incoming memories allowed by
  the context. I would use the stock rules for repeated and nested
  contexts first. They already handle retained operands above cuts.
  A new policy on a constructor needs its own compatibility proof.
  When a parent can read state that is invisible in every decision,
  agreement on decisions alone does not justify replacement.
* The [author assessment](author.md) asks who chooses the transition.
  Keep the grammar, binding choices, policy and its local law visible
  to the author. Inspect the references inside the entry separately.
  Make the caller use a returned residual on a new chunk. Merely
  displaying the current parse and a counter would test less.
* The [alternative](alternatives.md) replays the consumed prefix in
  the ordinary control. This can specify the intended choices even
  if it does more work. Restrict this comparison to deterministic
  letter transitions and read-only queries. When other events affect
  state, the control would have to replay those events too.

## A smaller representation

For a fixed language P and budget n, ask a residual for an exact
decision at every word w of length at most n. For a small alphabet
and small witness types this family of answers lives in the small
universe. The native trie is one level higher.

The Lean pilot proves the two representations equivalent. From
answers, take the empty query as the head. To form the child at a,
prefix each question with a. This needs no enumeration or equality
test on letters. Induction and the existing trie extensionality
theorem prove the two round trips. Nothing in this argument recovers
the author's chosen policy declaration or the syntax that built the
trie.

The second check consumes a prefix by following actual children.
Index the input depth as the remaining budget plus prefix length.
Each step then removes one letter and one successor in the same
reduction. A single depth conversion suffices at the command boundary.
The returned function agrees on every fitting suffix with the
original decision on the concatenated word. Advancing beyond the
budget returns no function. At the exact limit the empty query still
returns a decision, which can itself be negative.

The representation supports a client in the same invocation. It says
nothing about serializing executable functions between processes.
Test a concrete consumer and compare full decisions before selecting
a larger interface. Keep the command usable without this optimization
and compare observed choices even where recognition agrees everywhere.

## How the trial tests memory

The next pilot works with any state family over the bounded parser
indices. A structural recursion on the depth sends each state to a
trie with the given head and a child for each request. It is the
unique map preserving both observations and transitions. The proof
uses the existing word comparison and extensionality lemmas. Looking
up a word independently from the initial state and tabulating all
such answers gives the same trie. This comparison shares the policy
implementation. Testing whether that policy is the intended one
requires separate evidence.

For a concrete grammar, name a token accepting either the empty
word or one zero. Concatenate a repetition of this token with one
more occurrence of the same definition. An outer alternative has
two copies of that language. A separate state machine selects the
tag by reading a memory bit, updated after each letter. This leaves
the ordinary split order and treatment of nullable factors intact.
For any memory update the selected decision agrees with applying
the update over the word and tagging the ordinary proof parser's
choice. Recognition agrees with the independent regex recognizer
even when the tags differ.

An earlier implementation used well-founded recursion on the
depth projection of an index pair. The executable produced the
expected observations, but five proofs by decision got stuck.
Passing depth separately admits structural recursion. The same
proofs now reduce with the default limits. No proof about the
runtime of these representations follows from this result.

## Which changes in memory can a client see?

Fix a trie, a depth and an initial state for each policy.
`marked_eq` shows that the two marked tries agree exactly when
both policies choose the same tag on every accepted word within
that depth. This includes the empty word and every accepted
prefix. The proof compares each decision. A negative decision
retains no branch choice. A positive one injects the same witness
into one of two disjoint alternatives.

For a grammar accepting just one zero, a one-bit policy can start
on the right and remember each input bit. A stateless policy always
choosing left gives the same depth-one trie. Only the choice after
zero is visible. Remembering the negated bit instead separates them.
The comparison assumes the same inner trie and a policy that only
supplies the outer tag. It does not license replacing a policy
that also determines the split point.
