# Surface contributor context

Read the root `AGENTS.md` and `.local/LOCAL_AGENTS.md` when present. Follow `docs/agent-coordination.md` for broadcasts, work claims, design decisions and handoffs.

- This is **Surface**, the higher-level source language/frontend layer owned by Shahzad's team.
- The lower-level implementation is **Core**, under `core/`, owned by Jeff's team. Do not modify its active work without coordination.
- Keep syntax, semantic contracts and physical representation decisions distinct. Do not add runtime cost merely to implement source-level sugar.
- Record and discuss material language/interface choices before other agents build against them. Do not imply that a naming decision or formal model completes the implementation.
- Preserve the existing numeric prototype and independent verification fixtures while designing the Surface-to-Core interface.
