# Surface contributor context

Read the root `AGENTS.md` and `.local/LOCAL_AGENTS.md` when present. Follow `docs/agent-coordination.md` for broadcasts, work claims, design decisions and handoffs.

Start with `surface/README.md` and `surface/PROGRESS.json`. Read `surface/DECISIONS.md` before treating a previous proposal as settled, `surface/PLAN.md` for the active milestone, and `surface/CORE_INTERFACE.md` before lowering or interop work. Consult `surface/RESEARCH.md` for evidence instead of duplicating the full research corpus.

The current candidate reference is `surface/spec/SPEC.md`; its companion is `core/spec/SPEC.md`. Follow `docs/spec/README.md` for paired rule/manifest/source-lock updates and generated HTML. S0 syntax is concrete enough for examples and a grammar probe, but no production Surface compiler or automatic lowering is claimed. Preserve the alternative authoring experiments before a syntax freeze.

- This is **Surface**, the higher-level source language/frontend layer owned by Shahzad's team.
- The lower-level implementation is **Core**, under `core/`, owned by Jeff's team. Do not modify its active work without coordination.
- Keep syntax, semantic contracts and physical representation decisions distinct. Do not add runtime cost merely to implement source-level sugar.
- Record and discuss material language/interface choices before other agents build against them. Do not imply that a naming decision or formal model completes the implementation.
- Preserve the existing numeric prototype and independent verification fixtures while designing the Surface-to-Core interface.
- Production syntax, numeric defaults, the Surface implementation language, direct IR integration and additional backends are not frozen. Do not promote candidate choices or passing prototype tests into implemented Surface capabilities.
- Keep the checkpoint and decision ledger current after material work. Use the existing requirement/finding IDs and G0-G6 gates; do not create replacement pros/cons catalogues.
- Treat at least 2x token efficiency (Surface/Core ratios at most 0.50) as the unmeasured minimum gate; continue pursuing larger gains without treating 2x as completion. Read `surface/TOKENS.md`; never gain a ratio by weakening guarantees, hiding setup/glue or inflating Core verbosity.
- Preserve recovered SF feature contracts and the RP resource coverage from `surface/FEATURES.md`, `surface/features.json` and `surface/RESOURCES.md`. SSH stays an intact example among the profiles. Read `surface/SYNTAX.md` before inventing new spellings for recovered mechanisms.
