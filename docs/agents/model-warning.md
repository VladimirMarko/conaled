# Optional Codex CLI model warning

The [approved configuration file](../../.agents/model-policy.json) is the source
of defaults for the [task policy](task-authority.md#model-eligibility-and-trials).
The optional [monitor](../../scripts/model-warning.py) checks each submitted
Codex CLI turn and displays a hook message when its status changes: 🟥 for a
configuration outside those defaults, 🟧 for unavailable current configuration,
and 🟩 when the configuration returns to matching the defaults. Approved-to-approved
changes, the first approved turn and repeated identical observations are quiet.
The messages report configuration status; they do not enforce permission or
verify identity.

## Enable the project hook

[Project configuration](../../.codex/config.toml) declares the hook inline.
A trusted checkout needs no generated file or installation command. Start
Codex CLI from the development shell with Git and Python 3 on PATH, for
example `direnv exec . codex` with a separately installed CLI. The command
resolves the current Git root, including from a subdirectory or linked
worktree. The adapter uses POSIX file locking.

In a new session, review the command, script and policy before trusting it
in `/hooks`. Leave it untrusted or disable it there to opt out. Only the
operator grants persistent trust. Recheck trust after changing checkouts or
updating the hook. Codex CLI 0.177.3 reported the project command through
`hooks/list` before trust was granted.

If you previously ran `model-warning.py install --write`, remove just the
old monitor handler from `UserPromptSubmit` in `.codex/hooks.json`. Preserve
other handlers and keep that local file out of commits. Codex can run both
sources, including stale commands with absolute paths. The installer remains
available for custom configurations outside the project.

## Evidence and diagnostics

The hook accepts JSON on stdin and emits only `systemMessage` JSON. It neither
blocks a turn nor supplies `additionalContext`. The hook's model, session and
turn must match the transcript's session identity and latest matching
`turn_context`; only that record supplies effort. Missing, mismatched or stale
metadata produces an unknown warning. The reader examines a bounded transcript
tail and never substitutes the configured default or an earlier turn's effort.

Latest observations are separate JSON files under
`~/.cache/conaled/model-warning` (or `$XDG_CACHE_HOME/conaled/model-warning`).
They include session, agent and turn identifiers, model, effort, status and
evidence, without prompts or conversation contents. Concurrent sessions use
separate records and repeated observations are serialized. These are diagnostic
observations, not an audit log or proof of approval. Inspect a saved hook input
without changing warning state:

```sh
direnv exec . python3 scripts/model-warning.py inspect < hook-input.json
```

`--state-dir` selects a separate diagnostic directory for tests or another setup.
Monitor failures warn and let work continue. If hooks are disabled, untrusted or
timed out, the script cannot provide coverage; check `/hooks` when no expected
warning appears.

## Conversational approval

The monitor only compares the observed configuration with repository defaults.
Scoped approval in a conversation still applies under the task policy, but does
not change the indicator. An approved experiment outside the defaults remains
red; approval with unavailable configuration remains orange. Both let work
continue. There is no separate approval file to maintain.

## Tested boundary

Codex CLI 0.161.0 runs `UserPromptSubmit` after the current turn context is written
and renders `systemMessage` in interactive terminal history. It does not promise
red UI chrome; the solid red square is part of the warning text and its appearance
depends on the terminal font. The documented hook output has no color or severity
field. The monitor therefore uses a Unicode marker, without ANSI escapes or a
claim that the entire message is red. Recovery explicitly reports that the
configuration matches approved defaults. In this version,
`codex exec --json` omits those messages. Configured `PreModelRequest` hooks did
not run in the installed-runtime probe, so this adapter does not rely on them.
It checks submitted user turns, not every internal retry or delegated agent.
The monitor notices configuration changes at the next observed user turn.
Operators still select delegated configurations explicitly.

The [official hooks documentation](https://learn.chatgpt.com/docs/hooks) describes
hook trust and warns that transcript format is unstable. Runtime/version changes
can therefore produce unknown warnings; update the adapter from observed data
rather than guessing. Regression checks use the public commands:

```sh
direnv exec . python3 scripts/test-model-warning.py
```
