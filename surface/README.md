# Vive Surface

**Surface** is Vive's higher-level source language and frontend layer, owned by Shahzad's team. **Core** is the lower-level language and systems layer under `core/`, owned by Jeff's team. These names are locked.

Surface work covers source syntax, parsing, names, elaboration/inference, diagnostics and lowering through an agreed Core interface. `parser` and `frontend` may describe compiler components; they are not alternative names for this top-level layer.

This directory currently records the layer boundary. It does not yet contain a Surface implementation. The root `./vive` numeric research frontend and the independent Core frontend remain available at their existing entrypoints; integration is separate work.

Follow the repository `AGENTS.md` and [coordination protocol](../docs/agent-coordination.md). Coordinate interface decisions with the Core team and preserve its active work.
