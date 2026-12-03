# Future research

The [Surface plan](../../surface/PLAN.md) and [Core plan](../../core/PLAN.md) describe work in progress. This page records a deferred question and the conditions for revisiting it.

## FR-001 · Interactive compilation and live updates

On October 26, 2026, the owner deferred a study of compiling edits into a running program. Revisit it once Vive implements the agreed initial features, passes their correctness and integration checks, and demonstrates the intended runtime performance and deployment size.

There are two questions. The first is how much compilation work an edit invalidates. Vive already records dependencies for package builds. Start by [checking what a package build reuses](../../core/design/packages.md#what-the-compiler-reuses). The second is whether a running program can adopt a new body while its old calls, owners or workers are still live. That requires a rule for when the replacement takes effect and what happens to the existing state.

The original lead was [ra-jit](https://ra-jit.ix.dev/). A study would begin by pinning its [source](https://github.com/indexable-inc/blaze) and checking its [architecture](https://github.com/indexable-inc/blaze/blob/main/docs/architecture.md) and [supported edits](https://github.com/indexable-inc/blaze/blob/main/docs/support.md) at the same revision.

### Questions to investigate when ready

| Question | Proposed comparison |
| --- | --- |
| Which work can an editing session reuse? | Change a body, signature, layout and shared dependency one at a time. Compare a persistent session with a clean build. Record which inputs invalidate each result, cold startup, time from edit to result, peak memory and cache size. |
| Would a structured interface between compiler stages pay for itself? | Measure repeated parsing and source emission on the same edits. Identify which cost a proposed interface would remove before choosing a backend. |
| When can a running program accept an edit? | Try the edit with a live call, an owned resource and pending workers. Specify a safe update point or a restart for each case. Check observable behavior against independent expectations and a fresh process. |
| Does a developer finish the task sooner? | Compare complete, matched agent tasks, including failed attempts and repairs. Measure the production build's runtime, delivered bytes and dependencies separately. |

The first deliverable would be a pinned source review and one reproducible comparison, with the commands, independently checked outputs and a decision about further work. A separate experiment can explore an architecture that would require a different compiler or runtime.
