# Future research

These are retained leads, not current implementation commitments. Revisit each only when its entry conditions are met; preserve the active [Surface plan](../../surface/PLAN.md) and [Core design](../../core/DESIGN.md).

## FR-001 · Interactive compilation and live updates

**Status:** deferred at the owner's request, recorded 2026-10-26.

**Reference:** [ra-jit](https://ra-jit.ix.dev/) · [source](https://github.com/indexable-inc/blaze) · [architecture](https://github.com/indexable-inc/blaze/blob/main/docs/architecture.md) · [support and limitations](https://github.com/indexable-inc/blaze/blob/main/docs/support.md).

**Revisit after:** Vive's initial implementation is feature complete against its agreed scope, required correctness and integration gates pass, and the desired performance and deployment-size goals are demonstrated. This is a later evaluation, potentially a separate experiment or fork if the architecture changes substantially.

The reference advertises updates to a running program while retaining state and incremental builds after edits. Its architecture describes a persistent rust-analyzer query database, function-level code generation and reuse, plus explicit fallback when a change cannot be handled. Those are upstream descriptions, not results reproduced by Vive. Consult the current support matrix before testing: the landing page and repository documentation can describe different stages of development.

### Questions to investigate when ready

- Can a persistent compiler session reuse checked Surface/Core work and rebuild only what an edit invalidates? Compare body edits, signature changes, layout changes and edits to widely used dependencies.
- Could a structured stage interface reduce repeated parsing and source emission? Measure its benefit before deciding to replace the current integration boundary, compiler implementation or backend.
- Can live updates preserve resource custody, concurrent protocol state, active calls and observable behavior? Specify safe update points, rejected updates and restart conditions; compare against a clean rebuild with independent behavioral tests.
- Does faster iteration help complete agent tasks? Measure cold start, warm edit-to-result latency, invalidation accuracy, compiler memory, cache storage and repair cost on matched workloads.
- Can production builds retain their size and runtime targets without carrying development-only JIT, reload or daemon machinery? Compare complete artifacts and deployed dependencies, not just changed function bodies.

**First future deliverable:** a pinned reference review and a small matched experiment, with reproducible commands, independent output checks and a documented proceed/defer decision. No JIT dependency, hot-reload guarantee, backend replacement or performance win is adopted by saving this lead.
