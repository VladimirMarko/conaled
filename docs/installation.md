# Installing conaled

Install Git and [Nix](https://nixos.org/download/). Enable the Nix features `nix-command` and
`flakes`. Initial setup needs network access. Clone anywhere writable. If you already
have a checkout, start at `nix develop` in its root.

```sh
git clone https://github.com/VladimirMarko/conaled.git
cd conaled
nix develop
lake exe cache get
```

The shell supplies the tools. The last command fetches the pinned Lean
toolchain on first use, project dependencies and cached Mathlib builds.
Run `./check.sh --quick` for a quick check of the construction index.
For compilation and proof checks, see [build and audit](../README.md#build-and-audit).

## Returning to the checkout

Run `nix develop` again, or install direnv with its
[shell hook](https://direnv.net/docs/hook.html) to load the shell automatically.
Review [`.envrc`](../.envrc) and run `direnv allow` once per checkout.
You can then run individual commands with `direnv exec . <command>`.

See [new host setup](development.md#new-host-setup) for candidate verification,
GitHub access and the optional Codex warning.
