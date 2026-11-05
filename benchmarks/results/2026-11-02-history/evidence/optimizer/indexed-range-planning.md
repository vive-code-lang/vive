# Indexed range planning and occupied slots

The original indexed treatment halved the cost of selecting range proofs.
Complete exports cost about the same. After unification, the range pass
remains within 1% of its earlier cost across the eight selected inputs,
while the median complete export costs 12.1% more across 22 inputs.

| Comparison | Complete nativeC export | Isolated Range.select |
| --- | ---: | ---: |
| Original first treatment / parent | 1.0090× | 0.5685× |
| Fresh first treatment / parent | 1.0034× | 0.5668× |
| Original indexed treatment / parent | 0.9987× | 0.4965× |
| Fresh indexed treatment / parent | 0.9920× | 0.4977× |
| Post / pre, original order | 1.1207× | 1.0042× |
| Post / pre, independent order | 1.1211× | 1.0092× |

Each number is the median of the per-input paired ratios. Each complete
schedule has 60 warm-up and 1,312 scored children on one Xeon Platinum
8573C core. The original regrade reproduces every quantity in both saved
tables within one binary64 rounding unit. The fresh first and indexed
source treatments produce identical C on all 22 exports. On the
32-procedure scan, both treatments reduce actual solver entries from 64
to 32. The two frozen issuers both perform 32 solves. In the shipping
comparison, the DefraDB cursor and limit use their pin-specific published
frame wrappers. The other 20 compiler inputs retain the historical
program and omit the retired storage import where required.

## Where the whole-export cost changed

The owned-set export rises from 59.62 M to 86.00 M complete-process guest
instructions. Startup accounts for 0.154 M of that increase. The two
compilers enter the checker’s dataflow routine 87 times each, at 6.08 M and
12.01 M inclusive Ir. The post-unification checker spends 5.923 M Ir
recording which slots are present at each program counter. The isolated
range selector takes 242,851 and 241,989 Ir across the same 25 entries.
Named inclusive counts describe their respective call boundaries and can
overlap.

A source control uses one UInt64 to collect occupied slots in frames up to
64 slots and the original arbitrary-width loop for larger frames. It
reduces the owned-set bitmap from 5.923 M to 4.378 M Ir, saves 1.565 M Ir
on the complete set export and 2.662 M Ir on the complete PNG header
export. The median whole-export wall ratios across all 22 roots are
0.9795× and 0.9749× on two seeds. All 22 outputs are byte-identical.
Both issuers also agree at every one of the 473 checked program counters
in the 1-, 8-, 32-, 63-, 64-, 65-, 97- and 128-slot programs.

All 7,688 children across the four original-sized cost replays and two
bitmap-control export replays had zero parked-sibling busy ticks. The
prepared indexed default took 0.432 s. The historical full cost and
debugger comparison took 19.950 s.

[Raw process, pass, GDB and Callgrind observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/indexed-range-planning.json.gz) · [Commands, inputs and source treatments](../../../studies/core/range_planning/README.md)
