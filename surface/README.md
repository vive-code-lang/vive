# Vive Surface

**Surface** is Vive's higher-level source language and frontend layer, owned by Shahzad's team. **Core** is the lower-level language and systems layer under `core/`, owned by Jeff's team. These names are locked.

Surface work covers source syntax, parsing, names, elaboration/inference, diagnostics and lowering through an agreed Core interface. `parser` and `frontend` may describe compiler components; they are not alternative names for this top-level layer.

This directory holds the [Surface S0 specification](spec/SPEC.md), its [local HTML edition](spec/SPEC.html), the consolidated development plan and decision record. S0 has a concrete candidate grammar and a syntax-only probe; no production Surface compiler or automatic Core lowering is implemented. The root `./vive` numeric research frontend and the independent Core frontend remain available at their existing entrypoints.

Surface targets **at least 2x token efficiency versus equivalent direct Core authoring**, preserving guarantees and execution efficiency. This is an unmeasured minimum gate; improvement must continue beyond it. Routine instruction/cleanup/capture details should be inferred or lowered, with necessary boundary contracts kept explicit.

## Start here

| Document | Purpose |
| --- | --- |
| [Language specification](spec/SPEC.md) | Candidate grammar, full rule reference and shared Core compatibility contracts |
| [Paired-spec maintenance](../docs/spec/README.md) | How both references, generated HTML, source review and conformance stay aligned |
| [Plan](PLAN.md) | Goals, architecture, implementation order and acceptance gates |
| [Decisions](DECISIONS.md) | Settled choices, candidate mechanisms and open questions |
| [Core interface](CORE_INTERFACE.md) | Current checked target, bring-up commands and ownership boundary |
| [Research map](RESEARCH.md) | Original brief, requirements, findings and measured evidence |
| [Token target](TOKENS.md) | Matched-source and whole-task measurement, fair baselines and bloat review |
| [Recovered features](FEATURES.md) | Feature-by-feature preservation, evidence, limits and acceptance |
| [Resource protocols](RESOURCES.md) | Shared checking model and 24 resource profiles, including SSH |
| [Syntax lessons](SYNTAX.md) | Surface candidates recovered from the earlier design |
| [Authoring and deployment experiments](EXPERIMENTS.md) | Prior art, compact decision edits and contract-aware code sharing to evaluate |
| [Checkpoint](PROGRESS.json) | Machine-readable implementation status and next milestone |

The [next executable checkpoint](PLAN.md#first-executable-checkpoint) completes the initial scalar semantic cases and one automatic Surface-to-Core path, while the broader resource/concurrency corpus develops. The recovered ordering host entry and scoped traversal follow as concrete joint targets. Production syntax and numeric defaults remain subject to the agent authoring experiments.

The earlier research remains in `docs/vive/`; this directory consolidates the active Surface plan without replacing its evidence or moving the numeric prototype. Read documents on demand rather than loading the entire research corpus into every agent task.

Follow the repository `AGENTS.md` and [coordination protocol](../docs/agent-coordination.md). Coordinate interface decisions with the Core team and preserve its active work.
