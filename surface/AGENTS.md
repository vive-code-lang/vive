# Surface contributor context

Read the root `AGENTS.md` and `.local/LOCAL_AGENTS.md` when present. Follow `docs/agent-coordination.md` for broadcasts, work claims, design decisions and handoffs.

Start with `surface/README.md` and `surface/PROGRESS.json`. Read `surface/DECISIONS.md` before treating a previous proposal as settled, `surface/PLAN.md` for the active milestone, and `surface/CORE_INTERFACE.md` before lowering or interop work. Consult `surface/RESEARCH.md` for evidence instead of duplicating the full research corpus.

Follow `surface/TESTING.md` for independent expectations and full-flow integration. Update `surface/PROGRESS.json` at logical checkpoints; use `surface/STATE.md` after interruption. Never derive oracle expectations from the compiler under test or count a skipped native stage as a passing integration result.

Keep resume context focused on current work. Replace superseded next steps,
link compact qualification summaries and retain historical checkpoints through
the immutable Git references in `surface/history/README.md`. Do not append whole
run histories or unrelated completed studies under `active_work`. Preserve the
archived-field index, feature/resource ledgers, fixtures and original evidence pins.

Keep frozen Surface source fixtures, independently specified expected values and Git-bound provider/tool metadata with the relevant tests. Publish retained transcripts, observed outputs and captured copies of the run inputs as private Vive release assets. In the qualification summary, identify the Surface revision, the Core build used and the restore group. [Evidence storage](../docs/artifacts/README.md)

The current reference is `surface/spec/SPEC.md`; its companion is `core/spec/SPEC.md`. Follow `docs/spec/README.md` for paired rule/manifest/source-lock updates and generated HTML. The scalar-0 development profile checks and lowers its supported subset through Core. Broader S0 remains a candidate. Preserve the alternative authoring experiments before a syntax freeze and keep unsupported resource/host/traversal capabilities explicit.

- This is **Surface**, the higher-level source language/frontend layer owned by Shahzad's team.
- The lower-level implementation is **Core**, under `core/`, owned by Jeff's team. Do not modify its active work without coordination.
- Small Core fixes needed for Surface integration or stale-reference maintenance are authorized. Coordinate overlapping active paths and shared interfaces, while leaving Jeff's main Core development with his team.
- Keep syntax, semantic contracts and physical representation decisions distinct. Do not add runtime cost merely to implement source-level sugar.
- Record and discuss material language/interface choices before other agents build against them. Do not imply that a naming decision or formal model completes the implementation.
- Preserve the existing numeric prototype and independent verification fixtures while designing the Surface-to-Core interface.
- The Surface frontend lives in Lean under `core/Vive/Surface/`. Keep source semantics and procedure lowering there, and use `surface/tools/` for host tooling. Production syntax, numeric defaults and additional backends remain research choices. Do not promote candidate choices or passing prototype tests into implemented Surface capabilities.
- Keep the checkpoint and decision ledger current after material work. Use the existing requirement/finding IDs and G0-G6 gates; do not create replacement pros/cons catalogues.
- Treat at least 2x token efficiency (Surface/Core ratios at most 0.50) as the minimum gate; consult the current evidence before claiming it is met, and continue pursuing larger gains without treating 2x as completion. Read `surface/TOKENS.md`; never gain a ratio by weakening guarantees, hiding setup/glue or inflating Core verbosity.
- Preserve recovered SF feature contracts and the RP resource coverage from `surface/FEATURES.md`, `surface/features.json` and `surface/RESOURCES.md`. SSH stays an intact example among the profiles. Read `surface/SYNTAX.md` before inventing new spellings for recovered mechanisms.
