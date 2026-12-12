# OpenCode in conaled

Use OpenCode 2.4.2 or later with the root [configuration](../../opencode.jsonc).
The configuration selects GPT-6.3 Astra at medium effort for the built-in work
profiles, within the [model policy](../../.agents/model-policy.json).
The operator remains responsible for model selection and monitoring, including
explicit overrides and custom agents. Store credentials in the operator's
credential store, outside Git and the Nix store.

[Issue #749](https://github.com/VladimirMarko/conaled/issues/749) tracks actual
library-work trials and recovery checks. Configuration loading alone does not
establish suitability. The API promotional grant is an independent funding
choice; these workflows can be evaluated with existing authorized access.

## Tool scope and prompt cost

The project configuration disables OpenCode's image-generation,
video-generation and scheduled-automation tool plugins. Their descriptions
occupied context even in a short coding smoke test. Removing these plugins
reduces the tool catalog sent with coding requests; the resulting token and
cost savings have not been measured with a paid request.

Missing `generate_image`, `generate_video` and `automation` tools are intentional
in this repository. The automation plugin provides timers, recurring schedules
and event watches. This change leaves shell/file tools, skills, subagents and
their background work available. It does not cancel existing scheduled jobs
or change credentials, models, effort or compaction policy.

To restore a capability, remove its negative `opencode.tool.*` entry from
`plugins` in the root configuration. Restart OpenCode after editing and check
`/plugins` before relying on the capability. The setting applies to agents using
this project's configuration, including worktrees containing it; other projects
retain their own settings. Older conversation history may still mention removed
tools, so use a new session when comparing prompt overhead.

This uses OpenCode's documented
[plugin disabling syntax](https://github.com/anomalyco/opencode/blob/v2.4.2/services/site/src/docs/content/plugins.mdx#control).

## Delegation and isolation

OpenCode discovers this repository's `.agents/skills` through its compatibility
loader. Use General subagents for workflows that load skills, edit code or
delegate further. Explore retains its restricted discovery permissions.
General's extra `subagent` permission permits the nested implementation and
review workflow while preserving its other built-in permissions.

The nesting ceiling of 32 is arbitrary. It exists because OpenCode 2.4.2 has
no equivalent to the uncapped nesting in the Codex V2 baseline used for #749;
32 is not an established maximum required by conaled. Revisit it when OpenCode
offers an uncapped mode or a workflow reaches the ceiling. Aim for four live
agents, including the orchestrator, as in that Codex baseline. This is scheduling
guidance, not an enforced OpenCode concurrency limit.

A subagent starts with fresh context but shares the working directory. For
`design-challenge`, provide each assessor only the common problem and constraints,
and keep draft assessments independent until synthesis. For concurrent code
changes, assign separate Git worktrees and explicit file ownership. OpenCode's
spawn operation does not itself create filesystem isolation. Pass task authority,
requirements and validation obligations explicitly; parent history is not copied.

## Compaction policy

The client-side Astra window is deliberately capped at 272,000 tokens. A 10%
buffer targets automatic compaction at 244,800 tokens, following the installed
[Codex 0.161.0 threshold calculation](https://github.com/openai/codex/blob/rust-v0.161.0/codex-rs/protocol/src/openai_models.rs#L514-L537).
This cap is an operating policy, not Astra's API context maximum.

Native OpenAI compaction retains an encrypted checkpoint and recent messages
within a 64,000-token budget. The budget follows the Codex baseline selected in
#749; it does not guarantee identical retained messages. Native compaction uses
the session model and bypasses background summary generation. Background
compaction remains enabled for models using summaries.

The experimental job checkpoint includes child-session and background-job
identities to help resume delegated work. It is not a complete copy of every
descendant's history. After compaction or restart, reconcile outstanding work
with existing child sessions before delegating it again. Keep model and provider
stable while relying on native checkpoints. Diagnose rejected native compaction
before continuing the trial; do not silently substitute summary compaction.

The behavior and configuration shape follow the
[OpenCode 2.4.2 compaction guide](https://github.com/anomalyco/opencode/blob/v2.4.2/services/site/src/docs/content/compaction.mdx).
Record runtime failures and compatibility gaps in #749, including session
references, configuration, interventions and validation results, without secrets.
