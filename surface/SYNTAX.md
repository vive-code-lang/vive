# Surface lessons from the recovered design

Use the [implemented profile](spec/SPEC.md#implemented-scalar-development-profile) for runnable source. Use this guide to understand candidate choices and the guarantees behind them.

The [Surface S0 specification](spec/SPEC.md) now supplies one complete candidate grammar and complete examples; [SPEC.html](spec/SPEC.html) is its browser edition. S0 uses keyword-free function declarations and `:=` bindings as a reviewable experiment. This note preserves the alternatives and recovered mechanisms; production selection still requires the token/authoring gate.

The [recovered design](../docs/vive/20-vive-2-design.md) supplies useful semantic and syntax precedents. Carry its contracts into Surface without inheriting every spelling or implementation choice. Its interface sketches are proposed notation; the earlier Rust/LLVM implementation is reported ancestry, not a rebuilt or imported Surface compiler. The [feature ledger](FEATURES.md) preserves both achievements and remaining work.

## Principles carried forward

Express independent facts compositionally: ownership, dependencies/access, validity, representation, mobility, and outcomes/effects. A single storage category cannot answer all six questions. Infer facts that follow locally, and expose only the reusable contract a caller needs. Do not force six annotations onto every binding.

Products retain their fields' duties; a sum retains the selected arm's duties; a generic wrapper retains its type arguments' relevant dependencies and terminal policies. A scope-dependent observation need not borrow memory, while a checked index may additionally require a still-valid structural fact. These distinctions should be represented precisely by the checker even when source notation stays compact.

Closed interfaces and deterministic elaboration remain the boundary. Surface may hide instruction labels, private scratch slots and internal cleanup edges, but it must reconstruct them correctly and retain useful source mappings. Native flags and omitted checks require evidence about the exact subject they affect.

## Candidate source ideas

| ID | Idea and source | Surface use | What must be tested before choosing the spelling |
| --- | --- | --- | --- |
| SX-01 | Boundary modes `view`, `edit`, `take`; recovered value/interface sketches | Distinguish read access, exclusive edits and custody transfer at reusable interfaces; infer routine local uses | Compare verbs, symbolic forms and inferred forms; token counts, ambiguity, move/alias errors and public summary cost |
| SX-02 | Named value domains separate from layout; recovered numeric section and numeric prototype | Avoid repeated storage-width decisions in ordinary code; preserve explicit codec/FFI/precision boundaries | Underconstrained values, intermediate overflow, conversion errors and physical layout visibility |
| SX-03 | Direct outcome alternatives carrying responsibility; recovered `submit` sketch | Keep success, refusal-with-input and unknown-with-pending-owner distinct without repeated outer wrappers | Exhaustiveness, custody on each arm, propagation, cleanup and error API compatibility |
| SX-04 | Lexical task scopes with ordinary observation collections; recovered concurrency section | Infer scope dependencies; permit helper-created observations to live in appropriate collections while the scope owns the jobs | Escape rejection, dropped observations, helper-stack lifetime and unobserved result cleanup |
| SX-05 | Separate discardable and linear task results | Require explicit join/recovery where result abandonment would lose a resource | Cancellation, early scope exit and completed-but-unobserved linear results |
| SX-06 | Structured exclusive slice traversal; recovered implemented traversal | Express one high-level mutable traversal, lower to admitted disjoint loans and preserve original logical indices | Overlap rejection, readonly mutation, escaping references, uneven chunks and spawn-refusal fallback |
| SX-07 | Structured control and inferred block contexts; existing Core and first-principles review | Replace repetitive label/jump/frame plumbing while keeping explicit semantic outcomes internally | Evaluation order, joins, loops, recursion, error edges and source diagnostics |
| SX-08 | Compositional records, sums and generic wrappers | Reuse ordinary value syntax for resource-bearing data rather than a separate syntax for each handle family | Selected-arm cleanup, partial initialization, failed insertion and nominal/private boundaries |
| SX-09 | Compact stable public summaries; recovered lowering policy | Publish dependencies, mobility, error outcomes and facts actually used by callers; hide physical scratch state | Public invalidation, inference bounds and teaching/retrieval cost |
| SX-10 | Typed proof/evidence preservation in the compiler | Preserve checked-index facts, alias/access premises and lowering records behind concise source | Exact-subject invalidation, sound native attributes and bounded optimization work |

SX-01 through SX-06 are directly motivated by the recovered design. SX-07 through SX-10 synthesize it with the existing Surface review and Core implementation. They are candidates for authoring experiments, not a finalized grammar or a new list of implemented Surface features.

## Responsibility belongs in the result

This complete proposed signature comes from the recovered notes:

```text
submit(take request: Request)
    -> Applied(Receipt) | Refused(Request) | Unknown(Pending)
```

`Refused` returns custody rather than losing the input on error. `Unknown` returns an owned recovery obligation rather than authorizing a blind retry. Surface should make these alternatives easy to handle, infer routine routing, and reject paths that discard a required owner. A single boolean would erase necessary meaning. The words and punctuation above still need the token/authoring comparison.

The other recovered sketch makes capacity refusal explicit:

```text
choose_index(view input: PlanningInput, edit scratch: Scratch)
    -> Candidate(IndexId, OrderFacts) | NoCandidate
     | NeedCapacity(required) | PlanningError(code, subject)
```

The call retains no pointer; input and scratch remain caller-owned on every outcome. `NeedCapacity` exposes no usable partial decision. Treat these as contract requirements, not proof that their spelling is the shortest or most reliable.

## Compact resource use without hidden obligations

Resource acquisition installs custody before later fallible work. Infer normal lexical cleanup when a library supplies an admissible policy. Let ordinary helper calls and containers compose that policy; do not require callers to repeat the protocol graph, state parameters or generated cleanup edges. Keep explicit transfer, retry/recovery and external-effect decisions where the program genuinely must choose.

The same machinery should serve SSH, files, sockets, cursors, locks, task handles, GPU work and user-defined resource families. [Resource contracts](RESOURCES.md) define the shared model and acceptance cases. A separate new keyword or runtime registry for every family would defeat the token and bloat goals.

## Selection rule

The [authoring experiments](../docs/research/agent-authoring-and-deployment.md) extend these lessons with revision-bound typed edits, outcome forwarding and bounded dependency inference. They include direct prior art and rejection criteria; their sketches are not additional S0 grammar productions.

Use the [token protocol](TOKENS.md) to compare familiar text, compact text and structured edits with identical semantics and API access. Retain canonical spelling, bounded local inference and clear errors. Do not choose punctuation by character count, hide required API information in the benchmark setup, or advertise a one-shot guarantee from a grammar mask.

The preferred candidate is the one that removes repeated reasoning and source work while preserving guarantees, independent success rates, compile budgets and execution efficiency. The recovered notes provide mechanisms to test, not permission to freeze syntax without that evidence.

## Parameter access and writeback

The implemented scalar and copyable-outcome parameters are **values**. Assigning
one in a helper does not assign its caller's variable. The Core word bridge also
snapshots scalar arguments; a Core provider may write those snapshots on either
ordinary exit. Its declared output payload, not incidental input writeback, is
what Surface exposes. See the [independent writeback cases](tests/libraries/writeback/README.md).

SX-01's future borrowed `view` and `edit` parameters are a separate contract.
A read-only view must not satisfy a formal that can write the same storage;
exclusive edit permission must appear in the boundary contract and checked Core
mapping. Automatic copying must not hide that mismatch for reference/resource
values. The existing opaque-owner `edit`/`take` subset does not establish the
broader borrowed connector. Keep Core writeback semantics intact, and freeze
read/write capability, aliasing and both-exit cases before extending that path.
