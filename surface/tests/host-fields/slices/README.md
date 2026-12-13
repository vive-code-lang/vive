# Checked host slice lengths and indexed scalar reads

In [reads.vive](../reads.vive), `slices_words` evaluates `store.rows`
before it calls `position(n)?`. A failed conversion or index stops the
function before it reads a field of the element.
Use the [current replay commands](../README.md) for fixed inputs and native
callback traces.

## Original qualification

The following results and language restrictions describe the compiler and
fixtures at the cited revisions.

S-LIBRARY-008 adds bounded length and indexed scalar paths from explicit incoming
host roots. `Length(order.conditions.len)` checks the length contract;
`order.conditions[position(n)].desc` returns exact Bool;
`Item(store.rows[position(n)].value)` guards a word leaf. One indexed host-record
element is allowed per path. Intermediate slices/elements remain private typed
handles; no Source collection or escaping child value is added.

The receiver prefix runs before the index expression. A failure in that expression
clears the live prefix before trapping. A failed checked `get` leaves its selected
handle vacant and clears the prefix. Success reverse-clears all typed handles
before terminal domain guards. Existing Core instructions, host ABI and public
schema authority are unchanged. Plain literal positions use the existing Bytes
context rule through u64 maximum; other indices need determined numeric domains.

### Independent inputs and actual behavior

[Contract](CONTRACT.md) `7b0f7f2b4`, four [Sources](candidate.vive) `971ff2dba`,
[manual cases](CASES.json) `f35b059a4`, [diagnostics](DIAGNOSTICS.md) `18ba4e5b2`
and eight-method harness `4003e4f9b` precede production implementation. Fourteen
static cases cover real Order/Condition text-slice lengths, checked positions,
skipped reads, terminal bounds, distinct Row/Twin inputs and snapshots. Two
separate dynamic histories explicitly reuse the earlier changing-word controls
with the complete Store.rows prefix trace.

| Gate | Actual finite result |
| --- | --- |
| New Source methods | 8 |
| Affected host methods, normal / optimized Python | 51 /51 |
| Existing Bytes compatibility methods | 23 |
| Record methods normal / unit methods | 98 /77 |
| Pre-code handwritten-Core/accessor baseline | 42 Reference;84 static +12 dynamic each safe/raw native |
| Candidate, both lowering strategies | 28 Reference;56 static +8 dynamic each safe/raw native |
| Serial O0/O3 builds | 30 baseline +20 candidate |

Safe/raw observations are separate routes over the same histories. The handwritten
Core control uses the same disclosed path accessors; it is not a direct typed-host
cost baseline. Their Pos0..3 guard runs after the receiver callback, with raw Wide
input. This explicitly reproduces the selected index operation, not arbitrary
Source index-expression semantics. Getter Err becomes a modeled Source trap via
actual dynamic `Nonzero(n-n)` narrowing; no successful fallback is substituted.
Both the adapter and normalization remain part of future complete costs.

Reference compares original logical objects, including their input UTF-8 regions.
The native observer uses original Rust Order/Condition and Store Vec<Row/Twin>
backing, lawful private callback traces and independent resets before safe/raw
calls. It invokes the same public by-value entry. False has no Source payload;
its inactive raw word is observed separately. Callback counts are not loads.

### Retained corrections and limits

The first isolated runtime copy flattened a provider with a relative Core import.
That transport failed before behavior/builds; its report and producer remain
retained. Mirroring the frozen relative source layout fixed only the harness;
provider bytes, schema and manual answers were unchanged. The original parser
rejected the local `sum`. The [historical correction](loop-total.vive)
renamed it `total`. The current test checks the [original loop](loop.vive)
through both emitters.
Root's record-`len` fixture separately gained its missing module header without
changing expected member behavior. See [the explicit reviews](DIAGNOSTICS.md).

Grouped-zero/max-u64 literals and the corrected loop pass Source/both emissions
only. No maximum-index or loop native claim follows. A record's real `len` member
uses schema lookup; the pseudo-member applies only to checked host slices.

The maintained [runtime helper](runtime.py) and [observer](observer.rs.in) have
path-only portability edits after qualification; original producers, first
failures, bases/working changes, generated sources/bindings/companion diffs,
tapes/raw outputs and reports are in the [verified release packet](EVIDENCE-20261112.md).
This is finite development evidence, not fresh clean-source/tool qualification.

All 100 owned native outputs were retired: 188,375,592 summed logical file bytes.
Allocated blocks were not measured. No Cargo cache or new Core build was created;
the shared Core Lean cache remains for active consumers. Multiple indexing,
text values/comparison, aliases/storage/child actuals/escape, mutation and resources
remain excluded. No lifetime/native theorem, physical-load, performance/size,
full ordering replacement or minimum 2× whole-agent gain is established. #74 stays open.
