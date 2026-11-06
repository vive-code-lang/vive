# Vive documentation

Start with the [Surface specification](../surface/spec/SPEC.md) or
[Core specification](../core/spec/SPEC.md). Their HTML editions live beside the
Markdown files. Run `./vive docs --port 8787` from the repository root for the
local research atlas and browser editions.

| Area | Contents |
| --- | --- |
| [Project material and evidence storage](artifacts/README.md) | Choose between Git, release assets and local storage. Publish or restore retained evidence. |
| [Research](research/README.md) | Cross-layer studies, prior art, experiments and deferred leads |
| [Repository architecture](repository-architecture.md) | Module interfaces, test ownership, scoped commands and migration order |
| [Surface plan](../surface/PLAN.md) | Current frontend work, acceptance gates and implementation sequence |
| [Syntax highlighting](../editors/vive/README.md) | TextMate grammar for .vive files, VS Code installation and Shiki usage |
| [Core guide](../core/README.md) | Systems language, compiler, libraries and verification entrypoints |
| [Core plan](../core/PLAN.md) | Checked obligations, compiler phase costs, retained-code attribution and native/runtime validation gates |
| [Specification maintenance](spec/README.md) | Paired references, compatibility contracts and conformance workflow |
| [Design system](design/DESIGN.md) | Approved Butter & Ink UI, typography and motion rules |
| [Design context](design/CONTEXT.md) | Audience, voice and visual principles for agents |
| [Identity and assets](design-identity.md) | Golden Swing artwork and GitHub asset locations |
| [Coordination](agent-coordination.md) | Broadcast conventions, ownership and handoffs |
| [Licensing](licensing.md) | Apache 2.0 with LLVM exception and third-party notices |
| [Original project brief](project-brief.txt) | Preserved owner brief; later recorded decisions take precedence |

The root keeps the README, contributor instructions, license/notices, build
entrypoints and base dependency file. Optional dependency sets live in
`requirements/`; source and test directories keep their existing names. Private
configuration and generated output remain ignored and are not documentation.
