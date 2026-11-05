# Price the complete checked-count client

**Authored accounting contract; the new Core control, extra boundary cases and
all counts are unrun.** This is an informed control: its author inspected the
implemented catalogue and emitted products. The control was written from the
frozen dispatch/getter/outcome contract, not copied from generated Core. Do not
describe it as blinded, held out, optimal, or a minimum-2× result.

## Immutable inputs and one public job

The original [packet](../cases.json), [contract](../CONTRACT.md) and
[Source program](../program.vive) are fixed at
`9bdabd7ed6c9713dd8d4bb913df891afc35eacac`. Preserve all thirteen answers.
Use its exact explicit-prototype treatment, not a newly shortened substitute.
The [existing runtime receipt](../../../../docs/research/results/surface-projection-catalog/runtime.json.gz)
records the two treatments and requested inline/shared styles at actual
source/Core build `7856338a35da40cf8fd55fe1b848b29c2759f520`:
52 Reference and 104 native observations. It does not qualify this new control.

| Name | Exact authored input |
| --- | --- |
| G | Complete `surface/tests/projection-catalog/program.vive` at the packet revision |
| E | Complete UTF-8 `cases.json` → `treatments[id=explicit-prototypes].files["source.vive"]` at that revision; the exact materialized Source file from the runtime receipt |
| K | Complete adjacent [control.vive](control.vive), with its eventual reviewed packet commit/blob fixed before qualification |
| P | Complete `surface/tests/host-ordering/algorithm/provider.vive` at `c642f77a8de9e3138e9112d0a645eae759f83959` |
| H | Complete `core/bench/defradb-ordering/host.vive` at `062c7bfb846537c8f4d7c13666584d65e45c7fb6` |

E is authored Source embedded in immutable test data, not compiler output.
Record that Git blob plus JSON selector and require byte equality to its actual
materialized file. Count its language-file bytes, not the JSON test envelope.
Use Git object identities and exact retained bytes; invent no source-hash scheme.
P/H import setup and the four unused accessor bodies/historical policy remain
charged. No thin replacement provider or pruned schema is assumed.

All three clients perform one job: inputs are mode, `Order`, `Index`; mode is
0..3, Count is 0..4294967295, and the public result is nullary `Err` or `Ok(Count)`.
The native carrier is `Option<(u64,u64)>`: `Some((0,0))` is Err, `Some((1,n))`
is Ok, and `None` is guard refusal with no outputs or modeled Fault. Private
getter refusal is not itself the public failure exit. All public host inputs
are retained read-only; the ordinary scalar has the same value ABI whether a
particular Core export marks its local input `val` or ordinary.

K has one public entry, `run`, with ordered mode/Order/Index inputs and two fresh
success-only tag/payload words. It shares both getter call sites and one local;
it adds no adapters, companion entry, nominal declarations or duplicated policy.
Mode 0 reads Order; mode 1 reads Index; mode 2 reads and discards Order's outcome,
then returns Ok(0), including on ordinary Err. Mode 3 propagates Order Err,
returns Ok(0) for zero, otherwise reads Index. Every produced success word is
guarded **before** discard or dispatch. Nullary errors have no word to inspect.
The separate invalid-mode tail avoids manufacturing a live local solely to join
it with a post-getter trap. Admission must check those occupancy facts.

## Qualification precedes tokenizer loading

Freeze K's exact source/blob before running it. First qualify its exact checked
declaration and complete imported closure, then all thirteen unchanged literals
using the same seven original/one-body diagnostic providers and original host
values from the packet. Require actual Core admission, HostReference and safe
original-object O0/O3 Rust callers with the authored ABI. Observe allocation
attempts and unchanged inputs only across the call. Retain failures, full raw
streams, import-rebase records, sources/maps, tool/build pins and output cleanup.
An admission refusal is not a behavioral counterexample.

Also freeze these **additional** boundary histories, and qualify them on G, E
and K before using their equivalence for counting. Original oracles stay
unchanged. “Empty” is the original `empty-both` input; “one” is
`one-ascending-forward`. Provider names reference the original controlled packet
at `d4a1f4cb11011ae44a72c6ca27b28fc623cf908f`. Each row has Fault = null;
successful words are exactly as printed.

| ID | Mode | Input | Provider | Public ok / words |
| --- | ---: | --- | --- | --- |
| B01 | 4 | empty | original | false / [] |
| B02 | 18446744073709551615 | empty | original | false / [] |
| B03 | 2 | one | ordinary-error-host_order_count | true / [1,0] |
| B04 | 3 | one | ordinary-error-host_order_count | true / [0,0] |
| B05 | 3 | one | ordinary-error-host_index_count | true / [0,0] |
| B06 | 1 | one | queried-index-overflow | false / [] |
| B07 | 1 | one | index-upper, defined below | true / [1,4294967295] |
| B08 | 1 | one | count-overflow | true / [1,1] |
| B09 | 3 | one | count-overflow | false / [] |
| B10 | 2 | one | queried-index-overflow | true / [1,0] |

B01/B02 enter the emitted public word ABI directly: the Case guard must reject
before a getter result can escape. They do not widen Source Case. B03 distinguishes
discard from propagation; B08/B10 reject eager validation of unselected results.
B07 replaces **only** the `host_index_count` body with the exact text
`  set result 4294967295\n  return ok\n`. Preserve all headers, the other five
bodies and the one recorded relative import rebase. This is a deliberately
diagnostic word provider, not an honest field projection or huge allocation.

The existing fixture builder and input-only observers are trusted transport,
not expected-answer generators. Verify full/selected G/E APIs agree, exact host
schema authority, ordered ABI and masks, outputs, domain refusals and input
bytes. Pin each actual validator and dependency object. Reusing the old G/E
receipt across changed sources/tools requires an exact frozen path/blob and
tool-identity review or fresh affected qualification; no blanket documentation
exemption. A summary, synthetic receipt, successful syntax check or status flag
cannot authorize counting. Do not relabel the earlier execution as a fresh run.

## Four ledgers, equal factoring

| Ledger | G or E | K | Interpretation |
| --- | --- | --- | --- |
| Complete root | Entire G or E, including domains/outcome/group or prototypes | Entire K, including import and guards | Component diagnostic; shared setup excluded visibly |
| Complete loaded language closure | Root + P + H, each actual file once | K + P + H, each actual file once | Matched one-entry source totals after qualification |
| Cold language-source setup | Same complete closure, all P/H new to this task | Same complete closure | No cached-provider exemption on either side |
| Observed reuse/edit | Actual distinct caller/root changes plus actual new dependencies | Equally factored actual changes | Unrun; freeze real tasks/context delivery before pricing |

No extracted Core prefix is used. G/E share the exact same declarations/body
except the frozen group/prototype substitution. K may use idiomatic Core control
flow without recreating redundant Source declarations. Both sides reuse P/H
equally and keep actual import spellings. Never repeat identical Core clients
to create an N-task denominator, subtract a once-shared Source library while
charging Core repeatedly, or infer an amortized victory from hypothetical reuse.

Let g, k and d be independently summed token counts for G, K and common P/H.
The complete-source Core/Surface ratio is `(k+d)/(g+d)`, at most `1+k/d`
even if G could vanish. A 2× complete-source ratio would require `k >= 2g+d`.
This exposes the common-setup ceiling without predicting counts. This bounded
dispatcher is a diagnostic, not the representative corpus gate; every tiny
program need not universally compress 2×.

Generated Core/Rust and expanded private signatures are compiler products, not
authored-language baseline text. Retain them as behavior/closure evidence; do
not quietly add them to one source ledger or substitute them for K. Qualification
scaffolding, Rust host construction/binding/observers, compiler implementation,
teaching/retrieval, API contexts, failed attempts and repairs remain explicitly
outside these language-source totals and unmeasured for the whole-agent study.
This is not complete application setup or a cold-project cost result.

Only after all gates, use pinned tiktoken 0.12.0 `encode_ordinary` with
`cl100k_base` and `o200k_base`. Encode each exact UTF-8 file independently and
sum; keep comments, import lines and complete declarations. Publish exact
fractions and their direction for matched scopes, with root diagnostics apart.
Do not compare full versus selected query outputs as a tooling saving. This
tiny two-getter job cannot settle the minimum 2× corpus/whole-agent target,
runtime/compile performance, deployment size or broad catalogue usefulness.
