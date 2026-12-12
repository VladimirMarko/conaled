# Codex in conaled

The root [Codex configuration](../../.codex/config.toml), checked with Codex
0.172.0, trims capabilities unrelated to library work. Codex loads project
configuration for trusted projects. It disables image generation, the Pages,
Sites and Work Pets apps. Missing tools from these capabilities are intentional
in this repository.

App IDs come from the installed plugins' `.app.json` manifests. App controls
were used because a plugin `enabled = false` override left the remote plugin
inventory reporting enabled. These settings restrict the project's exposed
capabilities without uninstalling plugins or disconnecting the account.

The configuration preserves image viewing, shell/file tools, web research,
repository skills and delegation. It uses the [repository default model](../../.agents/model-policy.json)
and leaves effort, compaction, automation and permissions to the operator.
The existing optional model-warning hook
remains independent; see [model warnings](model-warning.md).

To restore a capability, remove its app exclusion, or the
`image_generation = false` setting for image creation. Start a fresh Codex
session after editing. An older conversation can retain descriptions of tools that are no longer available. Other repositories
keep their own settings; worktrees containing this configuration inherit it.

Verification used `codex features list` and `codex debug prompt-input` without
model requests. The latter confirmed that the excluded app namespaces disappeared while coding skills remained. It inspects initial
prompt input, not every later tool discovery or a billed request. Token savings
and effects on real task quality have not been measured.

Individual `skills.config` exclusions are ignored in project configuration by
[Codex 0.172.0's rule loader](https://github.com/openai/codex/blob/rust-v0.172.0/codex-rs/config/src/skills_config.rs).
It reads those rules only from user and session-flag layers. Therefore the
imagegen skill description can still appear even though its generation tool is
disabled; plugin skill descriptions may also remain. Revisit this limitation
when upstream supports project-level skill exclusions. Keep repository skills
available rather than disabling the entire catalog.

References: [configuration controls](https://learn.chatgpt.com/docs/config-file/config-reference)
and [project plugin configuration](https://developers.openai.com/plugins/build/plugins#enable-or-disable-a-plugin-for-a-repo).
