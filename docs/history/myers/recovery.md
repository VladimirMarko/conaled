# Recovering the Myers reference

The [archive](myers-reference.tar.xz) is 6,146,464 bytes. It needs no other
checkpoint. Extract into a fresh directory. Run from the repository root
with GNU tar, xz and SHA-256 utilities.

```sh
set -eu
archive=docs/history/myers/myers-reference.tar.xz
echo "5ef06f223f2077bf24fcd9750cd37ec9db456374d5f2dc7b71f99d50553e9dda  $archive" | sha256sum -c -
work=$(mktemp -d)
tar -xJf "$archive" -C "$work"
cd "$work/myers-reference"
sha256sum --quiet -c SHA256SUMS
```

## What was checked

We verified the 6,788 payloads against the supplied manifest of
`myers-876.tar.gz` (SHA-256
`409e673239cfb15e3f3f1f4fc6e5b344ee49da825d0288354706d377db74b377`).
All 2,440 source hashes match the producer's ledger. Retaining the whole
source tree keeps imports and pending proofs available without having to
guess the future use of individual lemmas.

| Location | External accepted | Pending |
|---|---:|---:|
| `src/Everything.agda` and direct files of `src/Orbifolds/` | 435 | 1 |
| `Coherent/` | 156 | 0 |
| `Intensional/` | 346 | 218 |
| `SemanticBridge/` | 805 | 479 |
| Total | 1,742 | 698 |

Look up a file in `sources.tsv`. Its comma-separated IDs join to
`receipts.tsv`. Conversely, selecting every row with a given ID recovers
the source list for that check, with exact hashes in `SHA256SUMS`.
For all 428 linked receipts we matched the complete recorded source hash
map against those files and checked the producer's acceptance, zero exit
code and stable-source fields. That covers 26,579 links, including overlap.
There were 406 full-target records, 21 inherited full-target records and
one inherited aggregate. The latter covers 586 files. It cannot certify
the entire archive.

The aggregate `Everything` receipt names Agda 2.8.0.2, Cubical commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7` and a wrapper invocation
with `--cohesion`. The other 427 receipts give the Agda binary hash below
and record `--safe --no-allow-unsolved-metas --no-allow-incomplete-matches`.
Four used `--cohesion`. Of 423 with `--without-K`, 53 used `--no-libraries`
and 370 specified a library file. Only `SemanticBridge-Everything` explicitly
requested `--ignore-interfaces`. These flags alone cannot establish which
dependencies were checked from scratch.

These tables summarize the external evidence. Receipt hashes identify
the originals. The raw receipts, logs, unsuccessful attempts, process
supervision, agent state, compiler binary and mirrored Lean checkouts
were discarded. A pending entry might never have been attempted. The
summary cannot establish compiler behavior independently. For a new
claim, rerun its actual target and examine its hypotheses.

## Independent replay

The following eight targets passed local Agda checks during curation.
The first six shared interfaces in a fresh project copy. The main theorem
started in a separate clean tree. The ordinary theorem used isolated
primitive data with interfaces ignored. These checks use the unmodified
sources and dependency bytes in the archive. We did not build all modules.
The Weil check emitted `UnsupportedIndexedMatch` warnings. Do not rely on
definitional reduction of those matches on transported data.

Use [Agda 2.8.0.2 for Linux x86-64](https://github.com/agda/agda/releases/download/v2.8.0.2/Agda-v2.8.0.2-linux.tar.xz)
on PATH. The distribution used had SHA-256
`2bcf24bb561b1be859bba841e5d67962d1616b3251bc147f878e4f60a2fbd9f7`,
and its `agda` binary
`3fe070780fa370f5b74e5716ebe42fb60ec6b0ad90d13f8ab45d2903abf39b84`.
The included [Cubical v0.9](https://github.com/agda/cubical/tree/b150186d2544e7efeddd31e5d14a8b9ecbb100f7)
sources include the library manifest, license and citation. From the
extracted directory above, run the following in a disposable shell.

```sh
set -eu
export AGDA_DIR="$PWD/config" Agda_datadir="$PWD/data"
mkdir -p "$AGDA_DIR" "$Agda_datadir"
echo "$PWD/vendor/cubical/cubical.agda-lib" > libraries
for module in AssociationCounterexample PredicateTransportCounterexample \
  HigherPropernessCounterexample ShapeOne CrispFlatPathCoherence \
  WeilSelectedSourceIncompatibility FullProperEtaleOrbifolds
do
  agda --no-default-libraries --library-file libraries --safe --cohesion \
    -i src -i vendor/cubical "src/Orbifolds/$module.agda"
done
mkdir -p ordinary/config ordinary/data
AGDA_DIR="$PWD/ordinary/config" Agda_datadir="$PWD/ordinary/data" \
  agda --ignore-interfaces --safe --no-libraries -i src \
  src/Orbifolds/Intensional/DerivedAtlasOrbifold.agda
```

Use a new extraction for a cold check. Sharing the default primitive cache
between the two modes caused an infective `--cohesion` import error in
`Agda.Builtin.Bool` during recovery. Separate data directories resolved it.
Version matching alone does not isolate the modes.

## What survived the working notes

The [paper assessment](paper.md) explains how to read the unchanged
`math/paper-map.json` and `math/corrections.md`. Keep the correspondence
judgments distinct from the compiler records. The remaining mathematical
chapters retain the external author's words. Some links, status claims and
references to absent workspace files are historical. For status use
`sources.tsv`. The working index was omitted. Three chapters retain only
these passages (one-based lines in 876).

| File under `math/` | Original lines | Subject |
|---|---|---|
| `source-interpretation.md` | 70492–71161, 76925–78473 | Bounded fragment, Morita comparison, classical image and scope of reduced theory |
| `presheaves.md` | 1–6897 | Sites, substitution, truncation, constants and global sections |
| `conaled.md` | 3358–3690 | Alternative formal Cartesian site, exchange and failure of left exactness |

The working notes contained proofs absent from the source tree. We
extracted 1,355 additional named Agda drafts from fenced blocks under
`drafts/`, with locations in `drafts.tsv`. For repeated names we took
the last matching block, without asserting it was the best version.
The [ten related Π drafts](bridge.md#source-interpretation-and-the-last-recoverable-proofs)
in `excerpts/` include alternative versions of two canonical modules.
Their original ranges and hashes are in `excerpts/pi.tsv`. These line
numbers predate pruning. Both collections are research leads with no
acceptance claim or guarantee of compatible dependencies. **Keep them
off the import path.** For example, search for `CoherentTwoGroupoid`
to explore the higher coherence experiments before designing a new proof.

## Earlier repository inputs

Every project source path in the five stored Myers archives appears in
876. Here are byte comparisons of the Agda files below their source roots.
The exact earlier inputs remain recoverable in the repository.

| Input | Identical / total | Disposition |
|---|---:|---|
| [022](../orbifold/agda-checkpoints/README.md) | 356 / 357 | Kept for [executable experiments](../../../experiments/agda-internal-retention/reproduce.py) |
| [080](../orbifold/agda-checkpoints/checkpoint-080/README.md) | 590 / 593 | Git pin, consumer reports and independent replay records |
| [083](../orbifold/agda-checkpoints/checkpoint-083/README.md) | 600 / 602 | Git pin and assessment |
| [096-10](../orbifold/agda-checkpoints/checkpoint-096-10-source/README.md) | 835 / 847 | Kept with its independent properness verification |
| [129](../orbifold/agda-checkpoints/checkpoint-129/README.md) | 1,026 / 1,037 | Git pin and handoff |

The changes from 080 and 083 are aggregate imports and pushout lifting.
129 also differs in torsor, base change, dependent family and code proofs.
For example, `DependentSheafIdentityBaseChange` now reexports a separate
comparison. Path coverage alone does not establish semantic equivalence.
Use the pinned inputs for claims about the old interfaces and checks.
