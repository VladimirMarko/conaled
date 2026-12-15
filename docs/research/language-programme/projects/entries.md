# Run a checked author project

Build the libraries in the development shell. Run from the repository root.

```sh
lake build Examples.ExpressionLibrary Examples.ProjectEntry Examples.ProjectWords Examples.ProjectReadings
d=experiments/expressions/scope
python3 scripts/forms-project.py run "$d/Pair.forms" words 0 1
python3 scripts/forms-project.py run "$d/Alarm.forms" sensor 3
```

The first command after setup prints `result 01001` and `saved 11`.
Try `-` for an empty word. The second prints `1`. Readings 0, 1 and 2
give `0`. Neither command requires an optimizer, a repair history or
a separate inspection step.

## What an author supplies

Start with [Pair.forms](../../../../experiments/expressions/scope/Pair.forms).
The file stem names the project. Use letters and digits, starting
with a letter. Keep imported projects beside the root source.

* `(from words example program)` brings the definition `example`
  from [words.forms](../../../../experiments/expressions/scope/words.forms)
  into scope as `program`. Every definition and proof is exported.
  Imported names stay local. Two projects can export the same name.
  Import each under a different local name. The tool rejects cycles,
  missing exports and duplicate bindings.
* `(library (Examples ProjectWords) (ScopedWords parsePair) read)`
  selects a declaration by its full path in a Lean import closure.
  Build the library first. The front end checks each explicit
  library on its own, even for unused declarations. The driver
  reserves the top-level module prefix `AuthorFile_` and rejects
  explicit library imports with that prefix in every author file.
  Keep the entire trusted library dependency closure free of that
  prefix too. The driver does not check transitive module names.
  Otherwise a generated file could shadow a dependency on the
  search path after the library check. The familiar
  `use` syntax selects names from `SquareKit.Author` with
  `Examples.ExpressionLibrary` imported.
* `(entry words execute expected meets read display)` packages five
  declarations. For small types A and B the program maps A to B,
  the specification is a predicate on A and B and the proof
  establishes it at every input and its computed result. The reader
  maps command arguments to A or an error. The display maps B to a
  string. Neither conversion has a proof obligation. The entry can
  use imported bindings for all five fields.

The [input project](../../../../experiments/expressions/scope/Args.forms)
supplies a pair of words and its projections. The root project combines
it with the existing scoped program, compiler and theorem. Its new
proof applies the old theorem to both inputs with a saved word.
An accidental change to the saved stack would violate this contract
even if the displayed result stayed the same.

[Alarm.forms](../../../../experiments/expressions/scope/Alarm.forms)
uses the [variant library](README.md). The detailed interpreter swaps
0 and 1 under inspection. The coarse interpreter leaves alarms alone.
The author runs the detailed program and projects its answer. The
proof specializes `swap_agrees` to the open program from
[ProjectReadings](../../../../Examples/ProjectReadings.lean).
The host library supplies the syntax tree, the two interpretations
and the general agreement theorem. The command knows nothing about
bindings, variants or stack machines.

## Inspect the choice

```sh
d=experiments/expressions/scope
src="$d/Pair.forms"
out=$(mktemp -d)
python3 scripts/forms-project.py emit "$src" "$out/files"
python3 scripts/forms-project.py replay "$src" "$out/files"
python3 scripts/forms-project.py inspect "$src" "$d/Pair.expected"
```

Emission writes a new directory. Each `AuthorFile_*.lean` contains
one project's source bytes, direct imports and qualified references.
The file `order` gives the module names in build order. Replay
compares the expected files with a fresh translation, then checks
that translation with Lean in a separate directory. Extra files in
the supplied directory play no role. Editing an imported author file, even adding
a newline, invalidates the old translation. Library implementations,
toolchain versions and the runner are external inputs. A library
change can leave translation bytes identical. Use a fixed checkout,
toolchain and checked builds when comparing runs.

The [inspector](../../../../scripts/InspectEntry.lean) imports a
freshly compiled module. It checks that the selected declaration is
a direct entry constructor applied to the five exact constants in
the [selection file](../../../../experiments/expressions/scope/Pair.expected)
after its two type arguments. Redirecting the program to a second
identity function can leave every output unchanged and still fail
this test. A dependency's entry cannot substitute for one in the
root. The driver supplies the list of root entries. This narrow
check rejects wrappers and polymorphic arguments with additional
instantiations. Use named monomorphic definitions at the boundary.

Inspecting references does not validate their bodies against author
intent. The [installed contracts](../../../../experiments/expressions/scope/Installed.lean)
independently state the expected meaning of both installed programs
in Lean. A different implementation satisfying those same statements
could still pass them. Conversely the intended declarations can be
chosen with a weak or mistaken specification. Inspect both.

## Trust and replay

The [driver](../../../../scripts/forms-project.py) builds one
module per author file in dependency order using the [single-file translator](../../../../scripts/forms.py).
It extends the identifier alphabet with underscores after the first
letter so a library theorem like `swap_agrees` needs no alias.
Lean supplies elaboration, conversion, inference, reduction and
kernel checking. A first version combined
all the projects before elaboration. A sibling import introduced
a higher-priority instance, changing an untouched provider's answer
from `soft` to `loud`. The [regression](../../../../scripts/test-forms-project.py)
now checks that the provider keeps its original answer. Importing
the new library directly into that provider could still change it.
The imports of a consumer include its transitive dependencies.
Use trusted libraries only. This is no sandbox. Running code relies
on Lean's executable implementations, including any overrides, the
driver and its choice of entry. An axiom report alone says nothing
about whether an override executes the checked mathematical function.

```sh
bash experiments/expressions/scope/projects.sh
python3 scripts/test-forms-project.py
python3 scripts/test-forms.py
```

The script keeps ordinary generated Lean files, proof dependency
reports and compiled examples in the printed temporary directory.
It compares the first run with the existing scoped command and
checks every sensor output. The tests cover malformed imports,
invalid proof arguments, missing evidence, bad input, edited
dependencies and equal-valued redirection. These are finite controls.
A general account of author syntax and elaboration remains open.
