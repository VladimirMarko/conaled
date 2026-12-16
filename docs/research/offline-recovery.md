# Rebuilding a controller without a package cache

A cold restore from a 3,968,798,720-byte archive took 16.8 seconds
to check and unpack, then 423 seconds to find dependencies, compile
and run the controls. This is the [bootstrap drill](bootstrap.md)
at a wider failure boundary. We retain a working Lean distribution,
including its native libraries and standard library. We lose all Lake
outputs for the project and its nine locked packages. We also lose
network access, earlier accepted artifacts and the built controller.

The recovered slice contains 29 project modules, 647 package modules,
the measurement adapter and the scoped stamp compiler. It does not
include the complete repository inventory, an independent build of
Lean itself, a fresh host OS, a replacement verifier or deployment.
An outage that also destroys the compiler needs an earlier recovery
point. No pre-existing conaled acceptance record participates.
The production compiler, dependency settings, verification scheduler,
source policy, integrity checks and proof audit are unchanged.

## Acquisition and trust

Use the [recorded project tree](https://github.com/VladimirMarko/conaled/tree/a835b2b169b86b0172dc87413000179667c8e39d)
on x86-64 Linux. This drill trusted the installed development shell
and source revision at capture. For each Git repository run
`git archive` with a tar destination on the exact commit, using the
project's manifest revisions for packages. Archive the complete
installed toolchain under `lean --print-prefix` with GNU tar. It
identified itself as Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Preserve the absolute
Nix store paths of Python and the ELF loader named by the installed
Lean binary. Query their combined closure with `nix-store --query
--requisites` and archive the listed trees relative to the filesystem
root. This included two different glibc builds. A different host
can require different paths. The unused absolute link to an external
archiver in the toolchain does not supply a C toolchain in this drill.

| Tar files | Bytes |
|---|---:|
| Project source | 434,944,000 |
| Nine locked package trees | 125,603,840 |
| Installed Lean | 3,152,271,360 |
| Python and loader closure | 255,979,520 |

Before unpacking, check the digest list against a separately retained
expected identity, then verify each individual archive. The SHA-256
of the twelve lines below, in order with two spaces before filenames,
LF endings and a final newline, is
`b6a94700d3ef12717ce8c1d004bc7d0091cc4694444e5e03c6ebd39a19ca2e41`.

```text
c886f4d9bb02713052e705d7fc8a228be5b17ed223e96defac5340f0b246a06a  Cli.tar
dfc77a2653509ca11006d0565deb41c758ec9d78bdbdb3dee0166313a8eda296  LeanSearchClient.tar
783be917495a9542f560760b5dcc2bace8bab269509d4e5c5819612232d59e0f  Qq.tar
49d149111e7625fbcbdcf2ac0caff833d1d5394cd9a01114ce3139aba4a60a23  aesop.tar
c6299b6825772068c2c777a6a609422cbc6ea69a87685137c3f1a9316fb20c24  batteries.tar
3be51496b0c8822e2c47b3eb5c3a701176b8da6106b012d37f805a8b60674cad  host.tar
9803258090290cc2be7b4a0d89c4892774f85a144042328d982c48b78a370c14  importGraph.tar
f2babe6cf53cfb53ea062bcd844ddf272f534927575f715c838085a596bdd741  mathlib.tar
8fbc7e5c0017fccb7615a41e3e1e5e87b880165e48fe3dc086969678d18fee0c  plausible.tar
b45db23b2357481b30760e6a52dc4180b2910b8d75978398a35d117c4562f84e  proofwidgets.tar
06aa04b23da89b3c1efe012ee97e1bbefa0c384426f0055dc2a3b24d56418a27  source.tar
7ae98d192ef2e957aab21e8f3ea675d8e8f1459cc803ec4b59b4514097ddbfe4  tool.tar
```

The digest identifies these bytes. It does not authenticate the
original acquisition. Preserve the expected digest independently
of the restore medium. Repacking changes metadata and can produce
different bytes. Keep the original tar files and their license notices
private. The project tree has no top-level license file at this
revision. Lean includes its Apache 2.0 license and a separate LICENSES
file. Cli has MIT terms and the other eight package roots contain
Apache 2.0 licenses. The Nix runtime includes components with different
terms. The pinned nixpkgs metadata lists Python-2.0 for Python, LGPL
for glibc, GPL for GCC, Bash, readline and gdbm, Apache 2.0 for
OpenSSL, and a mixture of other licenses for supporting libraries.
Package metadata alone cannot identify every embedded component.
No bundle or third-party code is distributed here.

The archived runtime is specific to these bytes. For example, the
loader closure was rooted at
`/nix/store/n51dhmdbik1kfrsm62j5knavmigwrl1a-glibc-2.42-84`
and the Python closure at the store directory used below.
The host still supplies the launch and extraction tools. Preserve
the two Python recovery files independently with their expected Git
identities, in addition to the twelve archived inputs.

## Repeating the drill

The [dependency builder](../../experiments/bootstrap/offline.py)
and [test](../../experiments/bootstrap/test-offline.py) are separate
recovery tools. Keep them with the trusted digest list. They postdate
the source archive, so copy both from the reviewed revision of this
report. The old project supplies the controller, tests and reference
roots. This procedure leaves the host package cache and checkout alone.
Never point the builder at an installed library tree. It creates
outputs in the extracted packages and refuses existing .lake directories.

Start in a development shell on a Linux host that allows unprivileged
user namespaces. Set `bundle` to the absolute directory of verified
archives and `digest` to the absolute file containing the checksums
above. For a new acquisition, establish a new trusted digest, choose
the archived Python path and adapt package names and pins. Review
archive contents and use trusted tar files only.

```bash
set -eu
umask 077
expected=b6a94700d3ef12717ce8c1d004bc7d0091cc4694444e5e03c6ebd39a19ca2e41
printf '%s  %s\n' "$expected" "$digest" | sha256sum -c -
root=$(mktemp -d)
mkdir "$root"/{proc,tmp,work,project,packages,tool,dev}
(
  cd "$bundle"
  sha256sum -c "$digest"
  tar -C "$root" -xf host.tar
  tar -C "$root/tool" -xf tool.tar
  tar -C "$root/project" -xf source.tar
  for name in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets
  do
    mkdir "$root/packages/$name"
    tar -C "$root/packages/$name" -xf "$name.tar"
  done
)
cp experiments/bootstrap/{offline,test-offline}.py "$root/work/"
(
  cd "$root"
  unshare --mount --net --user --map-root-user --pid --fork bash -c '
    set -eu
    mount -t proc proc proc
    touch dev/null dev/urandom
    mount --bind /dev/null dev/null
    mount --bind /dev/urandom dev/urandom
    cat proc/net/dev
    readlink proc/self/ns/net
    py=/nix/store/jy00n3jp5xj8s40n1fbldmkcr5n7avxc-python3-3.13.15/bin/python3
    exec env -i PATH="${py%/*}:/tool/bin" HOME=/work TMPDIR=/tmp \
      "$(command -v chroot)" . "$py" -I -u /work/test-offline.py
  '
)
```

The launcher enforces isolation. The test checks its PID and visible
interfaces as a diagnostic. It runs the dependency builder first, then
the archived controller and compiler tests. Compare package counts,
the reference inventory and the client observations below. Start each
cold replay with a new extraction, including after a partial failure.
The disposable root contains the original sources and fresh builds,
so retain it privately only as long as required for inspection.

## Isolation and discovery

The host supplies a trusted kernel, filesystem, clock, CPU, a namespace
launcher, GNU tar and checksum tools. Restore in a new private directory.
Create new Linux user, network, mount and PID namespaces with
`unshare`, mapping the caller to root only inside the user namespace.
Mount a private proc filesystem and bind the host null and random
devices. Change the process root to the disposable directory and
start the archived Python with a clean environment. The process saw
PID 1, one loopback interface, no home checkout, no Nix daemon and
no external package directory. The external network was unavailable
by kernel policy even if a build command attempted a download. This
is isolation of a trusted build, with no claim of hostile-code containment.
The runs used two low-priority CPU threads on a shared machine.

The module list remains the independent inventory for the project
slice. Give Lean a source path containing only the project and the
nine package roots, in reverse manifest order for the packages.
Starting from each listed project source, recursively request
`lean --src-deps`, resolve paths, deduplicate and stop at the archived
toolchain sources. There were no additional local project dependencies.
In both original runs the graph gave the following counts.

| Package | Imported modules |
|---|---:|
| mathlib | 375 |
| aesop | 132 |
| batteries | 64 |
| importGraph | 35 |
| Qq | 14 |
| plausible | 13 |
| proofwidgets | 10 |
| LeanSearchClient | 4 |
| Cli | 0 |

Compile the graph in dependency order, with at most two independent
jobs. Use the package root as the working directory. Set LEAN_PATH
to only the corresponding `.lake/build/lib/lean` output roots, initially
absent. Run `lean -j1 -EhasSorry -o OUTPUT SOURCE` with module-relative
source names and matching output paths ending in .olean. For mathlib
also pass `-DautoImplicit=false -DmaxSynthPendingDepth=3`. No package
build hook, native plugin build or prebuilt package object was needed
for these targets. These invocations bypass Lake. They do not recreate
Lake traces or establish equivalence to every setting of a full build.

Import discovery misses non-Lean prerequisites. The ProofWidgets
configuration can run npm and Rollup. This revision includes generated
JavaScript in version control. The imported modules read five assets
with `include_str`. Omitting `widget/js/interactiveExpr.js` from a
fresh source copy of `ProofWidgets/Component/Basic.lean` failed at
line 76. Restoring that file alone allowed compilation with the same
dependencies. Keeping only .lean files would fail. Recreating JavaScript
from TypeScript would require additional tools and package inputs.

To repeat the asset control after compilation, copy
`ProofWidgets/Component/Basic.lean` alone under its original relative
path in a fresh directory. Use the builder’s package output search
path, this fresh directory as the working directory and the same Lean
invocation. Check for a missing `interactiveExpr.js` diagnostic and
absence of an output object. Add the archived JavaScript at the
relative path above, creating its parent directories as needed, and repeat.

## Faults and restoration

With the archived Python and toolchain in the disposable root run

```sh
python3 -I /project/experiments/bootstrap/recover.py /tool/bin/lean /packages /work/recovered
```

The controller accepted a child exiting 0 and rejected one exiting 7
despite complete output. The [Python recovery driver](../../experiments/bootstrap/recover.py)
compared each adapter receipt with a separate direct execution of the
child. The stamp compiler produced [true, false], failed
on an unbound name, and after repair produced five false results.
The independent reference scan covered 2,218 declarations in 29
project modules. Source discovery uses Lean, and the reference scan
uses the same kernel. Neither supplies independent verification of
that kernel.

Stage an upgrade in a separate copy of the project by changing
`lean-toolchain` to `leanprover/lean4:v4.36.0`. Run that copy’s
`recover.py` with a new output directory and the archived 4.35.0
compiler. This tests an inconsistent deployment, without introducing
a second compiler. The version check rejected it before writing project objects.
Restore the entire earlier bundle into a second empty directory,
including the old pin, verify its checksums and repeat the source
rebuild from scratch. This time run

```sh
python3 -I /project/experiments/bootstrap/test.py /tool/bin/lean /packages
```

Both dependency graphs agreed. All earlier results recurred. The
second route also rejected a missing source, a mismatched compiler,
a missing import even with an inherited search path, and an unused
forbidden axiom.

| Stage | First run in seconds | Restore in seconds |
|---|---:|---:|
| Verify and unpack | 18.2 | 16.8 |
| Discover and compile dependencies | 354.9 | 357.9 |
| Build and compare the project slice | 56.6 | 64.8 including controls |

These two measurements used an exploratory driver. I repeated
the restore with the linked Python scripts in a third extraction.
With the package outputs absent, invoking `recover.py` directly
failed on the first Mathlib import. The new command rebuilt all 647
package modules and reproduced the scan and client results in
398.4 seconds after extraction. Running it on the same outputs
again failed the fresh-tree check. The separate asset and version
controls also reproduced.

Archive acquisition took 22.2 seconds with local sources already
available. These are single observations. The timings exclude fetching
sources, provisioning the host and transferring the archive to separate
media. Retain two independently identified generations. On a toolchain,
package or recovery-driver change, build the new generation and rerun
the fail-and-restore drill before retiring its predecessor. A monthly
two-core rehearsal of the short slice would use about fifteen CPU
minutes at the observed rates. Keep the existing full fresh build as a
separate check. The [full offline library drill](offline-audit.md) covers
the default library, including the hook assumptions, and tests for
a missing module against a separately retained source inventory.
