# Mixed-endian page loop attribution

The current Xeon worker checks all five span accesses in each record. The historical parent computes a prefix of complete records that fits the input, payload and marker spans. It handles the remaining record through the ordinary checked path. The final historical lowering additionally holds two mutable cursor words in registers and writes them back at each exit.

Disabling only the three bounded-prefix gates produced the exact current worker text on both seeds. The comparison linked all workers behind one current checked wrapper, moved their entry points through four 16-byte placements, and checked all eight original tapes before each timing cohort. Each seed used 12 paired blocks per placement.

| Tape | Current/old slow | Current/bounded prefix | Current/count-only | Current/carried prefix | Current/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| one | 0.998–1.015× | 0.970–0.993× | 0.983–1.005× | 0.961–0.984× | 0.865–0.890× |
| four | 0.978–1.023× | 1.025–1.053× | 1.090–1.114× | 1.084–1.104× | 0.848–0.869× |
| wide-page | 0.992–1.031× | 2.037–2.166× | 2.036–2.171× | 2.770–2.952× | 1.148–1.226× |
| partial-dst | 0.961–1.028× | 2.179–2.433× | 2.193–2.480× | 3.180–3.577× | 1.044–1.170× |

The ranges span both seeds and all four code placements. The bounded prefix accounts for most of the long-page improvement. Changing the loop counter alone adds little. Carrying the mutable cursors improves the wide and partial cases further. The carried prefix costs roughly 2–4% on one record and improves four-record conversion by roughly 8–10%.

The current and disabled-prefix workers each occupy 262 text bytes. The bounded worker occupies 637 bytes, and the carried worker occupies 589 bytes. The x86-64 lowering has an observable short-input and code-size cost.

| Complete conversion | Current Vive Ir | Rust Ir | Bounded-prefix Ir | Carried-prefix Ir |
| --- | ---: | ---: | ---: | ---: |
| one | 175 | 197 | 187 | 184 |
| full-page | 19,593 | 24,725 | 8,412 | 6,363 |
| wide-page | 311,433 | 393,365 | 131,292 | 98,523 |
| partial-dst | 19,577 | 24,705 | 8,422 | 6,373 |

M5 pre/post relocatable objects are byte-identical. Xeon pre/post worker text and marked counts also match. The repeatable Xeon/Rust gap belongs to the current loop shape on both Vive revisions. The [two-host stock results](core-page-cursors.md) and [historical replay](core-page-cursor-history.md) retain the distinct execution boundaries.

The wide-page and partial-destination results are tracked together. [Issue #237](https://github.com/vive-code-lang/vive/issues/237)
