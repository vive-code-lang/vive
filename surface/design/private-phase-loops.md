# Settle each writer according to its phase

A writer's type tells the caller what it can safely do next. Opening yields a `WriterClean`. Queuing bytes can return a `WriterDirty` or hand the clean writer back with an error. Flushing the dirty writer determines which terminal operation can settle it. Each iteration opens a fresh writer and settles the selected phase before continuing. [Implemented rule](../spec/SPEC.md#s-owner-016) · [Writer declarations and loop](../tests/resources/iteration-local-phases/sources.py) · [Qualified source corrections](../tests/resources/iteration-local-phases/source_corrections.py)

| Operation | Selected alternative | What the example does |
| --- | --- | --- |
| `queue(clean,a,b)` | `Err(returned,code)` | Close the returned clean writer and report the queue error. |
| `queue(clean,a,b)` | `Ok(dirty)` | Pass the dirty writer to `flush_outcome`. |
| `flush_outcome(dirty)` | `Cleaned(next)` | Close the clean writer. |
| `flush_outcome(dirty)` | `DirtyLeft(next,cause)` | Discard the known unwritten suffix, then leave the loop if discard succeeds. |
| `flush_outcome(dirty)` | `NoReceipt(next,cause)` | Release the uncertain writer. Replaying the offered bytes could write a prefix twice. |

## Keep source custody separate from frame transport

Both calls take their Surface argument. `queue` maps alternatives to separate Core exits. On refusal the physical input place can remain occupied, and the client uses the new binding `returned`. `flush_outcome` consumes the input place and supplies one stored variant. Matching it opens the active fields. In both cases, follow the selected provider's checked mapping from exit to Surface binding. [Core fixture](../tests/resources/iteration-local-phases/provider-native.vive) · [Provider exit mapping](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Signatures.lean)

## Nominals remain distinct

A clean writer and an uncertain writer can share a Core representation. Their declared finalizers still differ. Consider a provider returning `NoReceipt(next,64)` where the code domain ends at 63. The caller tracks `next` as `WriterUncertain` before validating the code. The failed check releases the uncertain writer once and leaves the output untouched, even if release itself returns an error. The original dirty binding has already transferred. [Literal histories](../tests/resources/iteration-local-phases/CASES.json) · [Finalizer rule](../spec/SPEC.md#s-owner-001) · [Finalizer output cases](../tests/resources/finalizer-owned-results/CONTRACT.md)

## What the writer study exercised

The independent packet specified two writer identities and separate offered byte pairs, `[17,33]` and `[18,34]`. The subsequent native observer recorded each writer's queued bytes, writes and terminal calls. The reference provider checked returned values and outstanding owners. The recorded execution used corrected byte arithmetic and covered counted and unrolled loops. The while form reached Core admission. These are scripted I/O histories. [Frozen contract](../tests/resources/iteration-local-phases/CONTRACT.md) · [Qualification and failed attempts](../tests/resources/iteration-local-phases/QUALIFIED.md) · [Current component tests](../tests/component/test_iteration_local_phases.py) · [Original proposal](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/private-phase-loops.md)
