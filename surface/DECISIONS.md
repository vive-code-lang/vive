# Surface decisions and open choices

Use this ledger when proposing a change to Surface. The `SD` entries record decisions the owners have made. The `SC` entries say what a design must preserve. Each `SO` entry identifies a question worth testing and points to the behavior a new design would have to support.

For a question about a program, start with the [Surface rule](spec/SPEC.md) and its [Core counterpart](../core/spec/SPEC.md). For work to pick up, use the [plan](PLAN.md). The [decision record at 6110b259](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/DECISIONS.md) preserves the original proposals, implementation sequence, measurements and rejected alternatives.

## Settled owner decisions

| ID | Decision | What it means for a contributor |
| --- | --- | --- |
| SD-001 | Vive has two language layers. Shahzad's team owns Surface and Jeff's team owns Core. | Coordinate changes that cross the [ownership boundary](../docs/agent-coordination.md#work-ownership). |
| SD-002 | Optimize for the cost of completing a task correctly with an agent. | Count context, tool use, failures and repairs. Human source readability is secondary. Keep diagnostics and documentation useful to the person directing the work. |
| SD-003 | Reassess inherited language choices, including machine-width types. | Specify the meaning of a value, the contract at an interface and its storage separately. The [first-principles review](../docs/vive/17-first-principles.md) explains why. |
| SD-004 | Target fast feedback, efficient execution, small deployments and a broad range of applications. | Compare equivalent workloads with idiomatic Rust, C++, Python and Mojo, using the [evaluation criteria](../docs/vive/11-evaluation.md). |
| SD-005 | The application acceptance test is a feature-equivalent DefraDB. | The [port](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/README.md) identifies the operations exercised so far. Application claims need independent integration checks and the size and performance of the complete deployment. |
| SD-006 | Both teams publish focused changes on shared `main` and preserve each other's work. | Follow the [coordination protocol](../docs/agent-coordination.md) for path claims, review and publication. |
| SD-007 | Original Vive contributions use Apache 2.0 with the LLVM exception. | Apply the [licensing guide](../docs/licensing.md) when retaining third-party material or distributing a bundle. |
| SD-008 | Golden Swing is the primary identity. Jive Club and Soft Shuffle supply supporting artwork. | Use the [approved Yuzu assets and Butter & Ink colors](../docs/design-identity.md). Keep the project README concise. |
| SD-009 | At least 2× token efficiency over equivalent direct Core authoring is the minimum target. | The [token protocol](TOKENS.md) requires Surface/Core ratios of at most 0.50 for matched source and complete tasks, including the cost of failed attempts. Pursue further savings while preserving task success, guarantees and execution performance. |
| SD-010 | Resource checking must apply across protocols. SSH is a worked example. | Keep the [resource profiles](RESOURCES.md) and their distinct duties when generalizing a rule. |
| SD-011 | Account for the guarantees and syntax ideas in the recovered design. | Track each guarantee in the [feature ledger](FEATURES.md) and evaluate proposed spellings in the [syntax guide](SYNTAX.md). |
| SD-012 | Surface and Core have paired language references with local HTML editions. | Follow the [specification workflow](../docs/spec/README.md) when either layer changes. |

## Constraints carried forward from the research

The [requirements](../docs/vive/05-requirements.md) give the acceptance conditions behind these constraints. The [research map](RESEARCH.md) traces each condition to its original study.

| ID | What a design must preserve | Related requirements |
| --- | --- | --- |
| SC-001 | The same observable behavior and safety across optimization profiles, including refusal and trap paths. | REQ-001, REQ-017, REQ-018 |
| SC-002 | Closed public interfaces. Contributors must be able to inspect inferred contracts and identify which callers need rechecking after an edit. | REQ-004–006, REQ-019, REQ-023 |
| SC-003 | Distinct obligations for memory ownership, local resource completion and the outcome of a remote operation. | REQ-007–009 |
| SC-004 | Optional runtime dependencies and an inventory of every component required to deploy the program. | REQ-010, REQ-014, REQ-021, REQ-024 |
| SC-005 | A fair trial of familiar syntax, compact syntax and structured edits before selecting production syntax. | REQ-002, REQ-003, REQ-019, G2, B017 |
| SC-006 | The 24 original requirement IDs and the disposition, conditions and costs of each of the [91 findings](../docs/vive/design-coverage.md). | REQ-016 |
| SC-007 | An explicit scope for each result. Identify what the Core model proves, what the Surface translation checks and what a native test observes. | [Translation obligations](spec/SPEC.md#vc-015) |
| SC-008 | Equivalent behavior and access to libraries in both authoring treatments. Count setup, adapters, retrieved context and repairs. Measure compiler and runtime costs as well. | [Token accounting](TOKENS.md) |
| SC-009 | Every outcome of a resource operation, including who must finish or recover it, which values it depends on and what the host promises. | RP-01–24, SF-001–042 |

## Candidate mechanisms and unresolved decisions

The middle column gives the starting point for an experiment. The question in the last column concerns a possible extension or a production policy. Use the [plan](PLAN.md) to determine which question is active.

| ID | Start from | Question to test |
| --- | --- | --- |
| SO-001 | [Numeric meaning and representation](spec/SPEC.md#vc-001) | What should happen when a literal has no contextual type? Compare domain, fixed-width and exact-integer policies, including intermediate overflow and storage cost. |
| SO-002 | [Private inference](spec/SPEC.md#s-infer-004) and [closed public contracts](spec/SPEC.md#vc-012) | Which annotations can a caller omit while retaining a unique contract, a useful error location and bounded rechecking? Include recursive calls and interface changes. |
| SO-003 | [Source forms](spec/SPEC.md#typed-cpu-programs) and [checked edits](EDITING.md) | Which authoring form lets an agent finish a held-out change with the fewest tokens across the whole task? |
| SO-004 | [Custody](spec/SPEC.md#vc-004) and [loans](spec/SPEC.md#vc-005) | Where would sharing, arenas or reference counting simplify ownership? Account for cycles, backing lifetimes and failures during cleanup. |
| SO-005 | [Outcomes](spec/SPEC.md#vc-003), [cancellation](spec/SPEC.md#vc-009) and [public effects](spec/SPEC.md#vc-012) | How can an asynchronous operation compose its own failure with a cleanup failure while preserving the caller's authority and recovery duties? |
| SO-006 | [Generic values](spec/SPEC.md#vc-007) and [call sharing](CALL_SHARING.md) | When does sharing a generic body save space after counting metadata and helper code? Compare specialization costs, rebuilds and hot-path execution. |
| SO-007 | [Surface-to-Core lowering](CORE_INTERFACE.md) and [host contracts](spec/SPEC.md#vc-013) | Can a new operation be expressed through checked Core procedures? Identify each exit, the host obligations and the observation that would distinguish an incorrect lowering. |
| SO-008 | [Lean frontend](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Frontend.lean) and [Core checker](../core/Vive/Core/Check.lean) | What would a different implementation, bootstrap path or backend improve? Compare build cost and execution using the same admitted source. |
| SO-009 | [CPU target matrix](../docs/spec/CPU.md), [Python interface](../python/README.md) and [resource profiles](RESOURCES.md) | For a proposed host or device, which calls, libraries, grants and deployment components does the application need? Qualify that combination on the intended target. |
| SO-010 | [DefraDB semantics](../docs/vive/19-defradb-language-design.md) and [port](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/README.md) | Which operations need exact key equality, approximate numeric comparison, distinct absent and null values, or canonical bytes? Check the real caller and codec before choosing a representation. |
| SO-011 | [Recovered syntax experiments](SYNTAX.md) | Can a shorter call, outcome or scoped observation preserve the same modes, error handling and cleanup? Count the cost of teaching the spelling and using it. |

## How earlier documents are interpreted

A fixture records what its producing revision accepted or refused. For example, early word-span trials rejected a module that also contained a byte view. [S-MODULE-023](spec/SPEC.md#s-module-023) checks the values, modes and capabilities at each use. The [borrowed memory rules](spec/SPEC.md#s-module-006) let both views share a module graph. The original refusal remains useful for reproducing the trial. A change to today's rule needs a case that exercises the affected call.

The early scalar implementation described in the archived ledger used a Python parser. The [Surface build](README.md) now uses the Lean frontend. The [root numeric prototype](../docs/vive/18-domain-frontend.md) remains an independent research control with its own syntax and transport.

## Development choices with bounded evidence

The [cursor fixture](tests/transitions/retained/program.vive) illustrates SC-003. Its declaration `open_cursor(take txn:Transaction) -> Opened` ends the caller's binding `txn` on either exit. The [Core provider](../core/design/protocol-obligations/regolith/cursor.vive) determines which place is live when the call returns.

| Exit | Live Core place | What the Surface caller does |
| --- | --- | --- |
| Success | `live`, containing the cursor and its transaction | Bind `Ok(live)` and close the cursor. |
| Refusal | `txn`, containing the original transaction | Bind `Err(retained)` and abort the transaction through `retained`. |

Reusing the old name on refusal would give the caller two names for one obligation. The [owner transition rule](spec/SPEC.md#s-owner-002) assigns that obligation to the selected result. The [independent cases](tests/transitions/retained/README.md) check both exits and modeled traps, and include a rejection for reuse of the consumed name.

## Recording a decision

Update the entry that owns the question. Give the reason for the choice and link the rule, the example that distinguishes the alternatives and the evidence with its producing revision. If a choice supersedes an earlier one, keep its ID and link the prior record. Put the next experiment in the plan and the detailed observations beside the fixture. Follow the [paired workflow](../docs/spec/README.md#choose-the-change-path) when the decision changes what a program can do.
