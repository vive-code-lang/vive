# CRC-32 in Surface

The [paired PNG chunk client](paired-chunks/README.md) checks file-order error selection over two independent scalar CRC computations.

Use the [typed library](../../libraries/borrowed-bytes/modules/checksum.vive)
for the whole input or a half-open byte window. Run this from the repository root.

```sh
./vive run surface/tests/libraries/borrowed-bytes/modules/checksum.vive whole hex:313233343536373839
python3 -m unittest surface.tests.component.test_crc32
```

The first call returns `Ok(3421780262)` for the ASCII bytes of `123456789`.
A successful empty window returns `Ok(0)`. A reader refusal returns `Err()`.
An invalid window or an invalid reader payload refuses the outer call.
The [component test](../../component/test_crc32.py) compares the typed
worker with the original observations and Python's zlib.

## Original CRC qualification

[The original program](candidate.vive) computes a reflected IEEE CRC-32 using existing
borrowed byte views, helper windows, count loops and checked bit operations.
One private helper owns the algorithm; `whole` and `window` expose tagged
`Reply { Err, Ok(Crc) }` results. No compiler, Core, grammar or provider API change
was needed.

The [contract](CONTRACT.md), [entry/Core controls](entry-contract.vive) at
`d72d2f5b8`, and [independent expected values](CASES.json) at `b95eb3f44` precede
implementation. [Oracle records](ORACLE.json) retain Python 3.12.7 and zlib 1.3.1
outputs independently of Vive. The algorithm author did not read those values,
Core controls or test harness.

## Historical tools

Set `LAKE` to Core's pinned Lake executable, following [Core setup](../../../../core/README.md).
These commands were exercised with the compiled declaration engine:

```sh
./surface/vive check surface/tests/algorithms/crc32/candidate.vive \
  --core-library surface/tests/libraries/borrowed-bytes/helpers/provider.vive \
  --core-query compiled --lake "$LAKE"
./surface/vive api surface/tests/algorithms/crc32/candidate.vive --entry whole \
  --core-library surface/tests/libraries/borrowed-bytes/helpers/provider.vive \
  --core-query compiled --lake "$LAKE"
```

Execution is through the existing callable byte-view C interface; the word-only
CLI runner is not a byte-input host. The normal API reply matches its frozen
contract. A first CLI probe omitted its required Lake option; correcting the
command required no Source change or runtime rerun.

## Finite qualification

| Cohort | Core Reference | Source Reference | Core native | Source native |
| --- | ---: | ---: | ---: | ---: |
| 16 lawful/window histories | 16 | 32 | 32 | 64 |
| 2 separate scripted provider refusals | 2 | 4 | 4 | 8 |

Native execution uses O0/O3 and both requested Source emission modes: 54 total
Reference and 108 native observations, with 24 native clients. Selected APIs
match frozen literals; input bytes remain unchanged. Ordinary `Err [0,0]`,
empty-input `Ok [1,0]`, and traps leaving both output sentinels untouched remain
distinct. Lawful checksum controls use the existing optimized Core stdlib;
scripted refusals use separate tiny controls and are not stdlib CRC parity.

The two requests share one Source algorithm. `window` emits identical checked
two-procedure Core in both modes. `whole` emits one procedure for inline and two
for shared. These are route checks, not independent algorithms or performance
comparisons. Six Source methods pass in normal and optimized Python; 77 unit
methods pass normally. Separate normal CLI check/API calls pass.

The first baseline attempt stopped after Core admission because the runner
resolved a relative Lake path under another working directory. It performed no
Reference/native observations or builds. Only that producer path was corrected;
all inputs, expected values, Core controls and Source remained unchanged. No
candidate or algorithm repairs were needed.

Reports/producers/working inputs are under
`/tmp/vive-crc32-runtime-1112/resolved-lake`, with the initial transport failure
retained in its parent. Normal tool receipts and exact runtime material are in the
[verified release](EVIDENCE-20261112.md). All 24
binaries retired 431,160 logical bytes after their consumers; allocated blocks
were not measured. No new Cargo/Core build; active shared Core cache remains.

This is a qualified example program, not a language builtin. General modules,
resources, Fault adapters, deployment/performance and whole-agent minimum 2×
cost gates remain open. Both specs retain draft 131 / contract 142: existing
contracts compose without a new language admission or reviewed-Core lock change.

The native qualification guarded input HEAD `aa2996388` with the exact saved
candidate; implementation is committed at `31f9e46f6`. The later merge of Core's
exact-shift/guard/probe work preserves those receipts. Post-merge Source tests
and static specs pass; the new Core optimizer is not retroactively qualified by
the earlier native run. The CRC stdlib/provider source used by the controls is
unchanged in that merge.
