# Indexed leading host captures

S-LIBRARY-011 lets a leading capture select one host-record element:
`view row := store.rows[position(n)];`. Exact field edges may follow the index,
so a captured result may also be a host slice. The borrowed receiver must start
at an actual explicit incoming root. Existing function scope, type authority and
no-copy/escape restrictions remain; there is no public capture type.

The receiver runs before the scalar index and its calls/guards. Each successful
initializer installs failure settlement for its own typed handle. A later index
or get failure clears its live receiver temporaries, then earlier captures LIFO.
The failed destination stays vacant. Normal callee return preserves caller
captures; callee initialization failure settles its own prefix before the caller.

## Independent inputs and actual execution

[Contract](CONTRACT.md) `9836ae89d`, [manual inputs/Core](CASES.json) `cf27207da`,
[diagnostic adoption](DIAGNOSTICS.md) `f895ed7ee` and nine-method Source harness
`fb143cbd6` precede implementation. Sixteen manually reasoned static cases cover
first guard/OOB, entry boundary, failure after earlier captures, post-initializer
body guards and caller/callee success/failure. Two native-only controls distinguish
changing leaf values from deep snapshots, and separate root selections from
incorrect receiver reuse. Values and callback traces are independently frozen.

| Gate | Actual result |
| --- | --- |
| Affected host methods, normal / optimized Python | 76 / 76 |
| Bytes/count compatibility / records normal / unit methods | 30 / 98 / 77 |
| Baseline Core/accessor Reference | 48 |
| Candidate Reference, inline/shared | 32 |
| Static native, each safe/raw route | 96 baseline + 64 candidate |
| Dynamic native, each safe/raw route | 4 Core-only baseline + 8 candidate |
| Serial O0/O3 builds | 18 baseline + 12 candidate |

Baseline completes before candidate. Source accessor controls compare stable
values/traps only, with no capture-trace or dynamic equivalence claim. Manual Core
and candidate compare exact capture traces. Typed Core admission/maps carry local
occupancy/settlement facts; callback logs are not native clear or physical get
counters. Native entry retains the existing by-value root-plus-word f2 carrier.
No caller-pointer sentinel or meaningful trap payload is invented.

Earlier-capture scalar index observations and trailing indexed Condition.fields
string-slice captures pass Source/both emitters only; no native result follows
for those two controls. The actual two-index provider fixture checks refusal
against real schema metadata, without admitting a second selection.

## First failures and replay boundaries

Pre-code Source tests fail at the earlier unsupported initializer fence. The first
candidate run exposed a test bug: it rejected numeric zero initialization of
ordinary scalar field destinations. The corrected test identifies declared
non-word handle slots; manual Source/value/trace/API expectations and production
code remain unchanged. Original failure logs are retained. An initial Bytes
command named two nonexistent test modules; the corrected explicit 30-method
suite passes. A broader component sweep was deliberately interrupted in an
unrelated historical ablation driver after 45 completed methods; it is not a pass.

The old parent N03 initializer is deliberately promoted. Its complete original
recipe still indexes its selected Row as a slice and now refuses S_TYPE there.
The original CASES/forecast stay unchanged; a separate correct Row body accepts.
No runtime failures, production repairs or oracle changes were needed.

[Runtime](runtime.py), [observer](observer.rs.in) and [saved reader](review_saved.py)
keep execution distinct from retained-data inspection. Portable path edits after
the original run add no fresh qualification. Exact working implementation/harness
diff, per-phase producers, inputs, Core/C/Rust and reports are retained in the
[verified release packet](EVIDENCE-20261112.md). Saved reports pass normal/optimized Python; altered
values, partial-init traces and missing rows refuse in both modes.

All 60 owned native outputs were retired: 112,827,760 summed logical bytes;
allocated blocks were not measured. No Cargo cache/new Core build. Shared Core
Lean outputs remain for active consumers. Core source/ABI/review lock are unchanged.
General lexical/captured-receiver views, text handles, resources, native refinement,
full ordering parity and the minimum whole-agent 2× gate remain open.
