# Codex in conaled

In a trusted checkout, the [project configuration](../../.codex/config.toml)
disables image generation and suggestions for uninstalled plugins. It also
hides the Pages, Sites, Work Pets and Notion app tools. These exclusions leave
other repositories and account installations alone.

Keep video understanding available for talks and rendering or FRP examples.
The video connector exposes comprehension tools. We found no separate video
generation tool to disable. Image viewing, shell and file tools, GitHub, web
research, repository skills and delegation remain available.

The configuration uses the [repository default model](../../.agents/model-policy.json)
and leaves effort, compaction, automation and permissions to the operator.
The project also declares an optional [model warning hook](model-warning.md)
that requires separate operator trust.

## App tools and skill listings

Use app IDs from the installed plugins' `.app.json` manifests.
[Project plugin switches](https://developers.openai.com/plugins/build/plugins#enable-or-disable-a-plugin-for-a-repo)
target local marketplaces. An earlier `enabled = false` plugin override left
the remote inventory reporting enabled.

An app exclusion can remove the tools while the plugin's skills still appear
in a session. The same applies to the imagegen skill with generation disabled.
[Codex 0.177.3's rule loader](https://github.com/openai/codex/blob/rust-v0.177.3/codex-rs/config/src/skills_config.rs)
still reads individual `skills.config` exclusions only from user and session
flag layers. Revisit selective exclusions when the project layer supports
them. Keep the repository skills and video understanding available.

## Verify or restore

From the repository root, run `codex features list` and
`codex debug prompt-input`. With CLI 0.177.3 we checked that
`image_generation` and `tool_suggest` were false, the recommended plugin list
and excluded app namespaces were absent, and GitHub, video understanding
and repository skills remained. The preview omitted plugin skills we saw
in a live session. It cannot establish the full skill list or billed token
savings.

To restore a capability, remove its app table or the corresponding feature
setting from the [configuration](https://learn.chatgpt.com/docs/config-file/config-reference).
Start a fresh session after editing. Existing conversations can retain old
tool descriptions.
