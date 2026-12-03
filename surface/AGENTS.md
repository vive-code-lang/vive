# Contributing to Surface

Read the [repository instructions](../AGENTS.md) and the local pointer in `.local/LOCAL_AGENTS.md` when present. Shahzad’s team owns Surface and Jeff’s team owns Core. The Surface compiler lives in [core/Vive/Surface](../core/Vive/Surface/) and its host tools in [surface/tools](tools/). Keep parsing, checking and lowering in Lean. Use the [coordination protocol](../docs/agent-coordination.md) to claim paths, discuss changes to shared contracts and hand off results. Small Core fixes for Surface integration or stale references are authorized. Coordinate work on active Core paths with their owners.

## Pick up a change

Start with the [reader guide](README.md), [current work](STATE.md) and [machine checkpoint](PROGRESS.json). The [plan](PLAN.md) identifies open decisions, and the [decision ledger](DECISIONS.md) records owner choices and constraints. Read the [research map](RESEARCH.md) for the original evidence before promoting a candidate design. Production syntax, numeric defaults and additional backends are research choices. Preserve the independent numeric prototype and alternative authoring experiments.

For a change to a language rule, read the [Surface](spec/SPEC.md) and [Core](../core/spec/SPEC.md) references together. Follow the [paired workflow](../docs/spec/README.md) for the manifest, source lock, generated HTML and conformance checks. Read the [interface guide](CORE_INTERFACE.md) before changing lowering or host interop. Distinguish the source contract from its physical representation. A shorter spelling should preserve behavior and execution cost.

## Update the reader’s guide in the same change

Follow the [documentation standard](../docs/documentation.md). Start with the page a caller would consult for the operation you changed.

| Change | Update and exercise |
| --- | --- |
| Source form or procedure signature | Update the [syntax guide](SYNTAX.md) and the corresponding paired rule. Run a checked example showing the input and the outcome. |
| Command, export or provider | Update the [build guide](BUILDING.md) and [interface guide](CORE_INTERFACE.md). Identify which launcher accepts the input and check the emitted client with the relevant Core or native tool. |
| Library operation | Update the [module and provider table](std/README.md#choose-a-module-and-provider). Use a real caller and describe what it owns on each exit. |
| Inspection, edit or recovery | Update the [editing guide](EDITING.md). Exercise the documented edit on a temporary copy and check the result. |
| Test runner or evidence | Update the [test guide](TESTING.md) or the family guide it links. Identify the producing revision, tool build, inputs, restore group and command. Keep dated receipts with their study. |

Preserve the existing requirement and finding IDs, G0–G6 gates, [SF feature contracts](FEATURES.md), [feature ledger](features.json) and [RP resource profiles](RESOURCES.md), including the SSH example. The [token protocol](TOKENS.md) sets a minimum goal of 2× efficiency against equivalent direct Core authoring, or Surface/Core ratios at most 0.50. Account for setup, glue, failures and repairs in both treatments. Preserve guarantees and execution efficiency throughout. Continue pursuing larger gains after meeting the minimum.

## Verify and hand off

Use the [test guide](TESTING.md) to choose an independent expectation and follow a changed program through the affected stages. Derive expected results from the contract. Report each stage’s actual exit code and identify skipped stages. State which behavior the model proves and what the host or native run observed.

Keep frozen source fixtures, independent expectations and provider metadata beside their tests. Follow the [artifact guide](../docs/artifacts/README.md) for release assets, restoration and cleanup. Vive releases are public. Publish only material suitable for public distribution and keep private coordination and transport details outside the checkout.

At a logical checkpoint, update [PROGRESS.json](PROGRESS.json) and the [decision ledger](DECISIONS.md) when their entries change. In [STATE.md](STATE.md), replace a completed step with the next question and link the owning test or study. Preserve superseded fields and their original revisions through the [checkpoint history](history/README.md). Keep `active_work` focused on work someone can resume.
