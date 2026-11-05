# Surface settlement source and terminal drops

Four settlement source forms each have an inferred, explicit, generation and ambient client. The registered command and each original accounting script both reproduced every archived source and declaration-context count. The two tiktoken 0.12.0 encodings, `cl100k_base` and `o200k_base`, gave the same client counts shown below. Each cell gives Surface / Core tokens. Provider, bridge, driver, observer and selected-declaration subtotals are in the [raw accounting results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/settlement-source-forms.json.gz).

| Source form and study | Inferred | Explicit | Generation | Ambient |
|---|---:|---:|---:|---:|
| Positional · `surface-settlement-positional-source` | 42 / 103 | 53 / 103 | 57 / 134 | 56 / 124 |
| Named results · `surface-named-result-source` | 53 / 103 | 64 / 103 | 72 / 134 | 67 / 124 |
| Canonical row · `surface-operation-settlement` | 48 / 103 | 59 / 103 | 65 / 134 | 62 / 124 |
| Provider-scoped · `surface-provider-scoped-source` | 46 / 103 | 57 / 103 | 62 / 134 | 59 / 124 |

Run `./benchmarks/bench study ID` from a checkout containing the original Git inputs with tiktoken 0.12.0 and both encoding tables available. These four correlated development clients measure source and supplied context. The original study left whole-agent cost open.

Omitting terminal scalar drops shortened each policy by 1,380 Core bytes and 2,268 C bytes. Arch Clang 18.1.8 produced byte-identical optimized machine text across the two source revisions for each policy and reproduced all 16 original artifact extents. Each source state passed 31 replacement and 10 preservation histories against the physical allocation, I/O and event oracle. The bounded command retained nine replacement and five preservation outcomes per state. [Raw footprint and execution results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/terminal-drop-artifacts.json.gz)

| Policy | Core bytes before → after | C bytes before → after | O2 machine text, both states | Linked ELF, both states |
|---|---:|---:|---:|---:|
| Replacement | 8,464 → 7,084 | 26,412 → 24,144 | 4,505 B | 21,680 B |
| Preservation | 8,299 → 6,919 | 26,012 → 23,744 | 4,537 B | 21,680 B |

The independent Ubuntu Clang 18.1.3 control measured 4,201 and 4,217 machine-text bytes and 22,160 linked bytes. Its before/after machine text also matched byte for byte. Run `./benchmarks/bench study surface-terminal-drop-artifacts --original` on Linux. [Historical toolchain and artifact options](../../studies/surface/terminal_drops/README.md)
