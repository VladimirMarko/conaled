# Installing conaled

Install Git and [Nix](https://nixos.org/download/). Enable the Nix features `nix-command` and
`flakes`. Initial setup needs network access. Clone anywhere writable. If you already
have a checkout, start at `nix develop` in its root.

```sh
git clone https://github.com/VladimirMarko/conaled.git
cd conaled
nix develop
```

Optionally check the shell before fetching Mathlib. Run `lean --version`
and compare it with [lean-toolchain](../lean-toolchain), then check that
`./check.sh --tooling` succeeds. The first Lean or Lake command downloads
the pinned toolchain if needed.

Fetch project dependencies and cached Mathlib builds inside the shell.

```sh
lake exe cache get
```

Run `./check.sh --quick` for a quick check of the construction index.
For compilation and proof checks, see [build and audit](../README.md#build-and-audit).

## Returning to the checkout

Run `nix develop` again, or install direnv with its
[shell hook](https://direnv.net/docs/hook.html) to load the shell automatically.
Review [`.envrc`](../.envrc) and run `direnv allow` once per checkout.
You can then run individual commands with `direnv exec . <command>`.

## New host setup

Keep caches, verification receipts and worktree metadata local to each clone.

- Run `lake exe cache get` in the checkout that will first call
  `check-candidate.py`. Its managed worktree links back to that checkout's
  package directory. Use a stable checkout for this step and
  [retire the workspace](candidate-verification.md#retire-the-workspace) before removing
  that checkout.
- For publication, check `git remote -v`, `git config user.name` and
  `git config user.email`. Configure Git push access and check
  `gh auth status` for tracker access. Credentials stay local.
  Follow [cross-host integration](agents/completion.md#cross-host-integration)
  when another clone may publish.
- Codex discovers the [optional model warning](agents/model-warning.md)
  in trusted projects. The operator decides whether to trust the hook.
