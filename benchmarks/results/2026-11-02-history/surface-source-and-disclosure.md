# Source accounts and editor disclosures

The complete source runs invoke 14 historical accountants at their public revisions. Each counts the authored clients, adapters, shared providers and observers named by that experiment with `cl100k_base` and `o200k_base` from tiktoken 0.12.0. Both tokenizers reproduced the recorded values in every edition. The separate editor runs count what an editor actually received or sent. [Per-edition counts and commands](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/source-and-disclosure.json.gz)

| Normal study | Complete measurement | Full command, warm Linux |
| --- | --- | ---: |
| `surface-ownership-source-histories` | Seven source forms covering wrapped, direct, policy, helper, retained, scoped and two-owner partitions | 3.75 s |
| `surface-collection-source-closures` | Four original vector, concrete instance, opaque collection and shared resource inventories | 2.88 s |
| `surface-operation-source-histories` | Three forwarding, body and continuation accounts with the original checked receiver reports | 2.09 s |
| `surface-provider-edit-payloads` | Ten captured Ticket/File editor treatments, including requests, replies, Surface, provider and foreign adapter | 0.51 s |
| `surface-early-editor-exchanges` | 12 context exchanges, 12 dependency exchanges, 17 formatting comparisons and two newly emitted API replies | 0.72 s |
| `surface-export-invocation-tokens` | Sixteen original export commands and the AV1 header’s source, provider and invocation accounting | 1.14 s |

The original Ticket edit disclosed 261 request bytes and 1,289 reply bytes, in addition to 456 bytes of Surface source and 876 of provider source. The same parts cost 763 or 767 tokens, depending on the encoding. These numbers come from the captured messages. The scalar API measurement actually invoked the historical frontend: all exports cost 538 / 539 tokens and the selected export cost 97 / 97. The AV1 header’s common provider cost 732 / 735 tokens.

The default command selects one historical account or a bounded set of exchanges. Add `--original` to run a full row of the table. Install `surface/authoring/requirements.txt` in a dedicated Python environment, then pass `--tokenizer-env /path/to/venv` or set `VIVE_BENCH_TOKEN_ENV`. Use `--artifacts DIR` to retain the actual measurements. These studies grade source and disclosure quantities. The separate native compiler and editor studies own runtime, allocation and compiled-artifact observations.

```sh
./benchmarks/bench study surface-ownership-source-histories
./benchmarks/bench study surface-operation-source-histories --case continuation
./benchmarks/bench study surface-provider-edit-payloads --original
./benchmarks/bench study surface-early-editor-exchanges --original
```
