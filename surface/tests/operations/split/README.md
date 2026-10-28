# Split completion: return backing, retain the late duty

This is a prospective source contract and an independently authored Core control.
`candidate.vive` is **not admitted by the current Surface compiler**. It reuses
S0's named product and Result notation; it does not freeze production syntax.
The [broader boundary](../../../../docs/research/operation-source-boundary.md)
explains the custody requirements and incoming-validation problem.

The candidate forwards the complete result of `target_first`. `Completed.data`
is reusable backing; `Completed.late` is a separate obligation. Refusal returns
the original pending read. Both alternatives consume the target receipt. The
local literal zero needs no fallible input guard while incoming duties are live.

| Source role | Required checked physical role |
| --- | --- |
| `Slot` | Exact retained `slice<word>` |
| `ReadBoth` | Opaque `Read<Both>` tied to that slot |
| `TargetReceipt` | Opaque `Receipt<Target>` tied to the same slot |
| `Completed.data` | `buffer<word>` returned on success |
| `Completed.late` | Opaque `LateAck` tied to the retained slot |

The proposed mapping infers these closed types from the checked public operation
declaration and named result fields. Surface aliases grant no private constructor,
field access or general polymorphism. No `resource: false` flag is interpreted as
permission to discard an obligation. The first slice forwards the complete result;
binding, destructuring and composing its owners require their own checked rules.

## Private transport, not a host ABI

`direct.vive` is the independent Core target for the candidate. Its ordinary `ok`
returns backing and LateAck; `err` returns Read<Both>. The local scalar is dropped
on both exits. These physical exits carry the two ordinary owning variants.
There is no third ordinary trap edge that may abandon custody.

This differs from the existing private terminal connector, which publishes a
closed scalar Result as tag/payload on Core `ok` and reserves Core `err` for its
post-consumption domain trap. Neither transport silently defines a universal
Result ABI. `Completed` is a source grouping flattened directly onto the private
success slots, **not an ordinary Core record**: Core cannot store the scoped
LateAck or Read<Both> in such a record or a generic stored Result. The exact view
dependency must survive any later destructuring. An owning caller must consume
the exact branch's live set; generic
propagation or a word-only host wrapper cannot erase it. No box, allocation,
scheduler, cancellation or implicit wait is introduced by the proposed product.

Before admission, qualify both physical exits and freeze source neighbors for
wrong phases, receipt kinds, output roles, lost obligations and invalid traps.
Then execute an independent provider driver that observes returned backing,
late settlement and real allocation refusal. Source acceptance alone cannot
establish any of those runtime results or an OS completion guarantee.

## Admission controls

`rejections.json` freezes ten positive/misuse neighbors. The Core checker must
reject the specific edited instruction for lost duties, consumed receipts,
wrong phases/kinds/roles and faults with live obligations. The test-only public
forwarder lives separately in `forward.vive.inc`: otherwise its unchanged exit
contract can mask the intended inner diagnostic when a negative example changes
the private function's exit set. Both draft failures that exposed this masking
remain in local logs; neither compiler nor intended rule was relaxed.

```sh
.venv/bin/python surface/tests/operations/source/check.py \
  --corpus surface/tests/operations/split/rejections.json \
  --core-tools-built-from FULL_REVISION --artifacts /tmp/vive-split-source
```

The candidate must still fail Surface compilation at this stage. These are Core
source-admission controls, not generated programs or native behavior evidence.

Frozen source `55c67a2a` passes all ten pairs with tools `684f68b6`; the
[retained source report](../../../../docs/spec/results/surface-operation-split-source.json)
contains all twenty checker commands and source-located rejection diagnostics.
The current Surface parser rejects the candidate at its record declaration;
that failure is not counted as an implemented ownership check.

## Independent runtime receiver

`cases.json` supplies literal expected results; neither compiler supplies the
oracle. `driver.vive.inc` is appended only to the scripted provider module,
which retains private issuer authority. It calls the separate client forwarder,
observes the returned buffer's zero, releases that buffer, rejects a stale late
acknowledgement, then settles with a matching receipt and recycles or retires
the identity. A stale target receipt must return the original read for retry.
Generations zero, seven and the full-word maximum cover ordinary reuse and
exhaustion. Those words stay in the Core fixture, not Surface domain inputs.

The C observer requires one real allocation and exact single release; its freed
word must be 777 after observing the original zero. Forced allocator refusal
happens before minting and leaves all five output sentinels unchanged. The source
orders backing release before late acknowledgement; native observations cover
contents and final allocation counts, not an external device timing claim.

```sh
.venv/bin/python surface/tests/operations/split/control.py \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-split-runtime
```

The required baseline is six Reference and 48 native observations over Clang
O0/O2, GCC O2 and fatal Clang ASan/UBSan, including actual allocator denial.
Three deliberately wrong but Core-admitted controls change the written value,
accept stale target receipts or accept stale acknowledgements. Each runs six
Reference and six native cases; its exact expected disagreement set is frozen
in `cases.json`. A crash or source rejection cannot satisfy this mutation check.
The Surface candidate is not compiled by this harness.

Frozen source/tools `16a35997` pass that complete baseline and all three policy
mutations. The [runtime record](../../../../docs/spec/results/surface-operation-split-runtime.json)
retains every command and observation. The earlier draft path mistake when
invoking Lean is a failed local preflight, not part of this successful cohort.

`forwarding-candidate.vive` preserves the shorter whole-contract alternative,
now admitted by the bounded private profile described below. It derives the
full contract from the provider while binding only local scalar inputs. The
[comparison plan](../../../../docs/research/operation-source-boundary.md#compare-whole-contract-forwarding-before-adding-product-machinery)
retains the earlier design comparison and complete token-accounting requirements.

The optional `--planned` receiver route now queries the real public provider,
projects the complete operation contract, specializes `value:0`, and generates
the private Core client through `operation_literals.emit_private`. Both ordinary
exits contain their separate typed roles; the only scratch value is dropped on
each branch. It runs the same literal oracle, real allocation observer and
admitted policy mutations as the hand-Core control. This internal emitter does
not parse either Surface candidate or establish a source-level connector. Keep
its report's source kind distinct from the original hand-Core qualification.

Frozen source/tools `80cb62d3` pass the generated-plan route: six Reference/48
native and all three admitted policies (18/18). Its
[separate record](../../../../docs/spec/results/surface-operation-split-planned.json)
includes the actual public query; the validator compares both exit sets with the
earlier independent role table and rejects confusing this with hand-Core or
Surface-source evidence. The original `16a35997` record remains unchanged.

## Concise direct-Core control

`compact.vive`, frozen at `f6618c5e`, preserves the same private contract using
Core's ordinary `?` refusal propagation and scalar-local return rules. It removes
unnecessary labels and explicit scalar drops; it does not discard an owning
obligation. The original explicit control remains unchanged. Use `--compact`
with the receiver command above to select this independent source.

At coherent source/tools `af656429`, this control passes the same six Reference,
48 native and three admitted wrong-policy runs (18/18). The
[separate record](../../../../docs/spec/results/surface-operation-split-compact.json)
retains every receipt against the original literal oracle. One earlier local
attempt accidentally selected Lean's bundled Clang without its standard headers;
it failed before native execution and is not counted in the qualification.

Use this stronger control for subsequent source accounting. Count the complete
provider, required context and any adapters too; a short alias alone does not
establish the minimum source or whole-agent acceptance gate.

The Core team's subsequent review supplies a stronger literal control:
`direct-literal.vive` calls the same provider with `0` directly and retains the
original private header. At `a0c82ac8` its local receiver passes all 6/48 baseline
and 18/18 mutant observations. Every retained receipt and all four generated C
products match the concise-local run; only the source/tool pins and source-kind
label differ. The [lossless record](../../../../docs/spec/results/surface-operation-split-literal.json)
reconstructs this separately executed run without duplicating its receipts.
Core's independent observations remain peer evidence, separate from this replay.

A direct Core literal requires a verified read-only scalar parameter. Retention
alone is weaker: a provider may change its retained word before returning.
`forwarding.py` includes that positive provider/source case and the corresponding
rejected literal Core call. Surface specialization keeps a private local for
such providers, then discards that local on both ordinary exits. Do not replace
it universally with a direct literal merely to shorten generated code.

## Private source forwarding

```vive
module completion;
finish = core.target_first(value:0);
```

```sh
./surface/vive emit-core-unit \
  surface/tests/operations/split/forwarding-candidate.vive --entry finish \
  --core-library core/bench/resource/owned-read/protocol.vive \
  --output /tmp/completion.vive
core/.lake/build/bin/vive check /tmp/completion.vive
```

Core's pinned Lake must be available; use `--lake /path/to/pinned/lake` when it is
not on PATH. `--core-query compiled` selects its compiled declaration engine.
Source checking alone reports `core_admission: not-run`; the second command
admits the generated private unit. It is not a native or public Surface entry.

The module contains private provider forwardings only: no local types, ordinary
bodies, imports, resource capture or public declarations. An explicit ordinary
Surface import named `core` retains its existing resolution and does not select
this profile. Bind every word input by name to a literal within the existing
Surface bound; the provider must retain it on both exits. Exact closed types,
view anchors, all unbound roles and ordinary exit sets come from the checked
public declaration. No private issuer or constructor becomes accessible.

For this operation, success returns backing and a live LateAck; refusal returns
the original read. Both consume the receipt. The one exact root remains live.
There is no scalar Result encoding, stored product, synthesized finalizer or
extra failure edge. The explicit `candidate.vive` product remains unimplemented.

`surface/tools/context.py` exposes the selected private contract; `--format
source` includes every alias's complete contract alongside the source file.
Public `api`, standalone execution and both host export strategies reject these
units. Function-body edits reject forwarding declarations because no body exists.

`forwarding.py` runs the frozen five positive and sixteen negative sources,
actual Core admission, private/host/exact-view boundaries and retained-word
writeback. Each Core case has a separate retained input. `control.py --surface`
then compiles the real source before running the unchanged reference/native
receiver and three admitted policy mutants. Keep its report separate from the
hand-Core and internal-plan records. Optimized Python is rejected rather than
silently disabling the evidence checks.
