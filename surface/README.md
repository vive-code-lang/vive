# Vive Surface

**Surface** is Vive's higher-level source language and frontend layer, owned by Shahzad's team. **Core** is the lower-level language and systems layer under `core/`, owned by Jeff's team. These names are locked.

Surface work covers source syntax, parsing, names, elaboration/inference, diagnostics and lowering through an agreed Core interface. `parser` and `frontend` may describe compiler components; they are not alternative names for this top-level layer.

This directory holds the consolidated Surface development plan and decision record. It does not yet contain a Surface implementation. The root `./vive` numeric research frontend and the independent Core frontend remain available at their existing entrypoints.

## Start here

| Document | Purpose |
| --- | --- |
| [Plan](PLAN.md) | Goals, architecture, implementation order and acceptance gates |
| [Decisions](DECISIONS.md) | Settled choices, candidate mechanisms and open questions |
| [Core interface](CORE_INTERFACE.md) | Current checked target, bring-up commands and ownership boundary |
| [Research map](RESEARCH.md) | Original brief, requirements, findings and measured evidence |
| [Checkpoint](PROGRESS.json) | Machine-readable implementation status and next milestone |

The next milestone is a differential semantic-contract corpus, followed by one small Surface program lowered through the existing Core checker and native backend. Production syntax and numeric defaults remain subject to the agent authoring experiments.

The earlier research remains in `docs/vive/`; this directory consolidates the active Surface plan without replacing its evidence or moving the numeric prototype. Read documents on demand rather than loading the entire research corpus into every agent task.

Follow the repository `AGENTS.md` and [coordination protocol](../docs/agent-coordination.md). Coordinate interface decisions with the Core team and preserve its active work.
