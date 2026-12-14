# Repository direction

This Lean monorepo extends Conal Elliott's work on
[compositional correctness and categorical compilation](README.md#compositional-correctness-and-categorical-compilation).
Compositional correctness is required. When implementing or reviewing a
component, check how its guarantees compose through shared interfaces.
Build a useful, maintainable library with sound mathematics and clear interfaces.

Use history to recover useful work, understand constraints and avoid repeated
mistakes. Assess interfaces against current needs rather than age. Keep records
and review proportional to correctness, usability, maintenance and recovery;
preserve useful mathematics and validation, and prune incidental history.

## Task guidance

- Before undertaking or delegating work, read
  [task authority and capability](docs/agents/task-authority.md).
- Before using or changing Codex project settings, read the [Codex guide](docs/agents/codex.md).
  Before using or configuring OpenCode, read the [OpenCode guide](docs/agents/opencode.md).
- Before editing `AGENTS.md`, read
  [writing-for-agents](.agents/skills/writing-for-agents/SKILL.md). Keep this file
  compact: universal rules and pointers with explicit reading triggers. Put
  situational detail in existing guides where appropriate; preserve requirements
  and their discovery paths when moving them, rather than duplicating guidance.
- Before exploring domain concepts or architecture, read the
  [domain guide](docs/agents/domain.md).
- Before implementing or reviewing a mathematical construction or its laws,
  consult the [reusable constructions index](docs/constructions.md) and
  apply its [maintenance and review rules](docs/constructions.md#maintenance-and-review).
- Before designing or reviewing library abstractions, read
  [architectural quality](docs/agents/architectural-quality.md).
- Before prioritizing architectural work or making trial/adoption decisions,
  read the [planning guidance](docs/language-direction.md#elegance-author-capability-and-language-constraints).
- Before running project commands, read the
  [development environment](README.md#development-environment); before changing
  tooling, read the [toolchain guidance](docs/development.md#development-environment).
- Before choosing validation, use the [command table](README.md#build-and-audit).
- For unexpected Lake integrity invalidation, failed integrity checks or suspected
  stale artifacts, follow the [incident runbook](docs/agents/lake-integrity-incidents.md).
- Before writing or reviewing Lean code, or using historical formalizations,
  read [formal development](docs/agents/formal-development.md).
- Before tracker operations, read the [issue tracker guide](docs/agents/issue-tracker.md).

## Implementation and completion

Use [implement](.agents/skills/implement/SKILL.md) for all implementation,
including documentation, tooling and skills. Account for the pre-edit baseline,
review snapshot and independent Standards and Spec reviews in implementation
plans. Reviews are required unless the user changes that requirement.
Continue an assigned loop. Planning and read-only investigation do not start one.

Before committing, publishing or finishing an implementation turn, follow
[completion and publication](docs/agents/completion.md).
