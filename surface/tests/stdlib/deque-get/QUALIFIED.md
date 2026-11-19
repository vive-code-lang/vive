# Copied std.deque lookup

Additive Source API under existing permission; D326/C338 stays unchanged.

| Pin | Revision |
| --- | --- |
| Frozen lookup packet | `866c5172629344388bf44b7b8e82643abfccce55` |
| Source library | `ab58c2bcc582f39e0782cefc1d4c3c5812c45d6a` |
| Runtime source | `1bda21a57035535610fec456bc7613b52d439c53` |
| Unchanged compiler tools | `588ee8bc84df75f6cb40571649d8292e53c4c1b7` |

## Recorded qualification

Source/Core preflight and 14 focused methods exit 0. Runtime/supervisor exit 0 in 83.587 seconds: 44 commands, 32 Reference and 96 native observations, four maps and 12 retired hosts; ordinary O0/O2 completes before ASan+UBSan. All eight original deque input/output case objects are reused with zero new contexts/oracles. First/last/end/MAX/empty reads, front99 mutation/readback/restore and saved-copy checks preserve the original ring/order/allocation/refusal/finalization tuples. Actual catalog/plan checks establish exact deq loan origin, retained inputs and fresh success refword; private DequeWord/producer and the previous eight public contracts stay hidden/unchanged as applicable. Public get adds only a copied Value/Empty query; existing resident/certified copied-return logic closes references before publication. Compiler tools are unchanged and not rebuilt; no Core/lowerer/ABI/general borrowing/native owner API, fresh full/performance/size/token or lifetime theorem is claimed.

| Gate | Actual exit | Scope |
| --- | --- | --- |
| focused | 0 | {'methods': 14, 'unittest_seconds': 4.675, 'seconds': 4.792788285994902} |
| runtime | 0 | {'seconds': 83.5869491630001, 'commands': 44, 'Reference': 32, 'native': 96, 'maps': 4, 'ELFs': 12, 'new_independent_histories': 0, 'reused_input_histories': 8} |
| ordinary gate | 0 | {'commands': 36, 'Reference': 32, 'native': 64, 'maps': 4, 'ELFs': 8} |
| sanitizers | 0 | {'commands': 8, 'native': 32, 'ELFs': 4} |

[REUSE.json](REUSE.json) retains all eight original deque input/output objects:
eight reused histories, zero new. First/last, len/MAX and empty reads are checked
in genuine wrapped/grown ring states. Front99 mutation/readback followed by exact
restoration tests the saved original word before the old independent drain and
finalization tuples. These are added observations, not new input/output oracles.

The real catalog reports retained deq/index inputs and a fresh success-only
refword item loanFrom deq (reference0/output2/parent0), with no alternative/paired
origin. Private DequeWord and producer stay hidden; public get returns only a
copied Value or Empty(0), distinct from trapping conversion. Normal/return closure
reuses qualified certificates and drops; no borrowed descriptor or native owner
entry is exposed. Old eight public APIs/vendor receipts remain. No build, Core/
lowerer/ABI/generic borrowing, performance or lifetime theorem is introduced.

Receipts: `.research-cache/evidence/std-deque-get-linux-20261118-local`.

All 12 owned ELF hosts retired: 2232320 allocated bytes (2200240 logical bytes) recovered. This Source-only cohort created no Cargo output or compiler rebuild; retain the active Lean cache.
