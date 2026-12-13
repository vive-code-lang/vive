# Call a byte library across modules

The [client](client.vive) passes a view to the [CRC library](checksum.vive).
The public `Count` and `Reply` types come from that library. Its private
checksum worker and imported byte readers stay private.

```vive
import "checksum.vive" as crc

pub fn window(input:bytes, first last:crc.Count):crc.Reply
  return crc.window(input, first, last)?
```

A valid empty window has checksum zero. An invalid window refuses before
the checksum runs. If a reader refuses inside the checksum, the successful
call returns `Reply.Err()`. The [component test](../../../component/test_byte_modules.py)
checks the [original cases](../../../algorithms/crc32/CASES.json) directly
and through a relocated export.

```sh
python3 -m unittest surface.tests.component.test_byte_modules
```

## Historical two-module qualification

The following profile, results and commands describe the original compiler.

[The contract](CONTRACT.md), [client/library sources](packet/source.vive) and
[API/refusal packet](CASES.json) were frozen before implementation. Canonical
`Reply`/`Crc`/`Count` identities remain nominal. Private helpers, Core prototypes
and private domains stay private. One incoming read-only root per byte function,
checked helper windows, nonescape and existing staged outputs remain unchanged.

Both original parsed facts and reconstructed Linked partitions retain their
structural authority. This does not authenticate arbitrary invented Python
metadata or source omitted from it. Additional/transitive imports, resources,
host objects, Words views, projection groups and operation units remain outside
this bounded graph, including unused declarations. Scalar-only module behavior
and raw/internal fences remain intact.

The first prototype admitted the old `builtin-Bytes-unused-import` refusal:
a scalar client importing an unused byte library. The unchanged 35-case unit
caught that widening. Requiring actual public defined byte APIs on both sides
restores the refusal; no old oracle was relaxed. The first unit failure remains
retained.

Refusal forecasts are separate from semantic guarantees. Original malformed or
private declarations hit earlier import, visibility, pending-operation or body-
scope barriers. Those original forecasts and observations remain in the packet
and diagnostic ledger. Informed controls reach the intended nominal/resource/
shadowing boundaries. Linked replay captures the actual module-aware provider;
a bare provider cannot resolve canonical private prototype names.

## Finite qualification

The narrowed gate passes 11 module Source methods in normal and optimized
Python, 39 Source/adjacent methods normally and all 77 unchanged unit methods.
Actual normal CLI check/API and dependency context calls pass; the selected API
matches its frozen literal. A separate eight-history/13-command normal-tool cohort now passes dependency
closure and freshness, stale/private-edit refusals with no mutation, valid
physical editing and refreshed context. Context/editor revisions are compared
only within their own protocols. This adds no Reference/native or cost rows.
Its first query automatically rebuilt the declaration host tool after the Core
merge; that Lean/C host build is disclosed separately from zero program builds.

| Explicit CRC reuse | Reference | Native O0/O3 | Clients |
| --- | ---: | ---: | ---: |
| Standalone library, two requests | 36 | 72 | 16 |
| Imported client, two requests | 36 | 72 | 16 |

Totals are 72 Reference / 144 native observations: 64/128 lawful/window and
8/16 separately scripted provider-refusal observations. Canonical selected APIs,
unchanged bytes and staged pointer activity pass. Both window requests retain
identical emitted Core; they are not independent algorithms. Baseline/candidate
captured tool identity records match exactly. No new Core optimizer or peer-fold
qualification is claimed.

All 32 binaries retired 536,560 logical bytes after consumers; allocated blocks
were not measured. The runtime cohort used existing captured Core tools. Baseline
guard is `28f88f699`; candidate guard is `5c20e26e7` plus the saved narrowed
working patch. D132/C143 reviewed existing Core/ABI/window/frame compatibility
without refreshing the Core lock. The later normal-tool cohort rebuilt its
declaration host, as disclosed above.

[Retained evidence](EVIDENCE.md) includes the first failures, exact working
patches, runtime reports and separate normal-tool histories. All 198 release
members were freshly downloaded, restored and checked byte-for-byte; both saved
readers pass without rerunning the compiler or programs.

 Explicitly reused CRC histories are compared through
standalone and imported programs; they are not new holdouts. Requested helper
modes are not independent algorithms. Source admission, runtime, normal tools,
imported-source edits/stale revisions and complete agent costs remain separate
gates. No Core, ABI, numeric lowering or default changes are intended.
