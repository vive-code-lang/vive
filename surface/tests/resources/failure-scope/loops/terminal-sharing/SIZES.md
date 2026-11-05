# Terminal text regressions removed

The private rewrite removes 32 machine-code text bytes from each main loop
entry against the fresh original scope expansion. It erases the earlier
16–32-byte regressions against explicit cleanup and worsens none of the eight
rows. **Every complete ELF remains 16,336 bytes.** This is a text-layout result,
not a smaller application or complete deployment.

The [runtime gate](README.md) qualifies 300 Reference / 900 native observations,
including controls and five frozen holdouts. Inventory `df040f13` compares those
fresh artifacts under identical Clang 18 `-O2` flags and identical dynamic
dependencies. The [raw report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/size.json)
retains all 72 section/symbol/dependency commands, generated C sizes and whole
ELF sizes. No old compiler result is relabeled as a new measurement.

| Policy / calls / entry | Explicit text | Original scope text | Shared tail text |
| --- | ---: | ---: | ---: |
| Keep / inline / run | 2,369 | 2,401 | 2,369 |
| Keep / inline / early | 2,081 | 2,081 | 2,081 |
| Keep / shared / run | 2,385 | 2,401 | 2,369 |
| Keep / shared / early | 2,113 | 2,081 | 2,081 |
| Replace / inline / run | 2,353 | 2,369 | 2,337 |
| Replace / inline / early | 2,081 | 2,081 | 2,081 |
| Replace / shared / run | 2,353 | 2,369 | 2,337 |
| Replace / shared / early | 2,113 | 2,081 | 2,081 |

The selected exported function also shrinks; the raw symbol receipts distinguish
its bytes from total `.text`. Section/file layout absorbs the reduction in the
complete executable. Do not turn smaller generated C or function bodies into a
whole-binary claim.

The size gate passes, but the option stays private and default-off. Normal
marked loops remain closed; admission, broader programs, compiler cost, runtime
throughput, whole-agent cost and complete applications require their own gates.
Next add admitted wrong-shadow/nested controls, and reconcile new Core C81
without changing these C80 qualification pins.

## C81 compatibility replay

Reviewed merge `896e924d` preserves Core C81. Fresh reconciliation admits 356
retained terminal programs, matches 268 declaration snapshots and all 56 C
exports, and preserves 22 normal loader refusals. This is a compatibility replay;
the runtime/size numbers above keep their C80 pins. The public bundle separately
executes 86 Reference / 258 native observations under C81. The full Surface unit
suite now passes 927 tests. Tail-specific admitted wrong transformations remain
next; no normal-loop admission follows from the size gate alone.
