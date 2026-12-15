# A postcard with a printed label

Extend the supplied draw language with one binary binding operation
`imprint(b ↦ body, source)`. Make it a distinct symbol in the extended
signature with its own direct interpretation, translation and local proof.
It must work inside other expressions and with arbitrary children.

## Scope and effect

Child 0 is the body, with one fresh word slot named `b`. Child 1 is the
source, in the surrounding scope. Both children can refer to the enclosing
variables. Evaluate the **source first**, exactly once, even when the body
ignores the slot. Bind its entire result to `b`. Run the body once on the
remaining tape. Each read of `b` returns the same word without consuming
tape. On success, return the source word followed by the body word and
leave the body's unread tape. If either child fails, the whole operation
fails with neither a word nor a remainder.

Keep the original meanings of variables, `take`, `cat` and `save`. A draw
requires one bit. Finishing with precisely no bits left still succeeds.
The two free variables `x` and `y` read the left and right input words
respectively. Both words and the initial tape range independently over
all finite bit strings, including the empty string.

## Program

Build this exact term, using the new symbol. The notation names bound
variables for readability.

```
postcard =
  save(take, a ↦
    imprint(b ↦ cat(b, cat(take, cat(a, y))),
            cat(x, take)))
```

Select `postcard` on arguments `- 10 0011`, in left, right, tape order.
The dash denotes the empty word. The display should read

```
word 001010, tape 1, saved 11
```

## Evidence and comparison points

* Expose `lang`, `direct`, `code`, the new symbol `imprint`, its local
  proof `imprintLaw`, and the open term `postcard`. Prove agreement for all
  operations on related children under arbitrary allowed changes of
  scope, stores and slot assignments. Give the theorem `checked` with
  the supplied `Exact` conclusion for **every** extended term over the two
  variables, every left word, right word and tape, every typed stack tail
  and every value of that tail. Preserve the tail on failure too.
* Give the embedding of all old terms and justify preservation of their
  word, remainder or failure, and saved stack, including under binders.
  Prefer a checked theorem. A separate bridge proof or a precise
  structural argument identifying the remaining formalization gap is
  acceptable for this embedding. Provide the four embedded old terms
  as `shared`, `twice`, `skip`, `nested`, with checked comparisons or
  instructions to check them. Keep the baseline files and old entries
  available unchanged.
* Export `postcardRun : Request → Reply` executing the assembled term and
  `postcardSpec : Request → Reply → Prop` requiring `matchesInput` for the
  direct interpretation of that term on the request. Prove `postcardLaw`
  for every request. Use `SingleDraw.readWords` and `SingleDraw.display`
  with the supplied saved value. Supply a six-line `postcard.expected`
  naming the selected entry followed by the exact run, specification,
  proof, reader and display declarations in that order.
* On the project route put the entry `postcard` in `Postcard.forms`.
  On the ordinary Lean route expose `SingleDraw.Postcard.entry_postcard`
  from `Postcard.lean` as a direct `AuthorProject.Entry` constructor
  application and provide a way to run it without the author reader.
  On either route give a short map from the names above to their actual
  modules and qualified names, plus build and run commands.

Use the supplied protocol for independence, file boundaries and reporting.
Identify any unmet obligation explicitly.
