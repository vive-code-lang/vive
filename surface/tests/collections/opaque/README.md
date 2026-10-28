# Reusable opaque resource modules

The development candidate lets a Surface module publish a resource and checked
operations without exposing its representation or widening the native ABI.
Its bounded native receiver is qualified; paired D46/C45 has Core boundary
review and is published at `21bb5ba2`.
Read the [qualification contract](PROTOCOL.md) before extending it.

The library declares the type and one explicit checked finalizer:

```vive
pub resource Numbers using release;
pub acquire(cap:Count) -> Result[Numbers,Refused] = vector_init[word];
pub release(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];
```

Importers call the public operations. Only the declaring module can bind Core
operations against that resource, so repeating a prototype cannot recover a
private constructor or terminal. Equal physical layouts do not merge nominal
identities. Two aliases of the same module still refer to the same type.
Ordinary public Surface helpers may retain one explicitly declared `edit` owner.
Resource-bearing operations appear in the source API as `surface_only`; choosing
one as a native entry rejects. Public scalar signatures retain their old API.

Peer freeze `5edd5665` precedes candidate `d5527443`. Core found a successful
provider-binding forgery in that candidate; `2f366d72` restricts bindings to the
defining module. These original Mogball commits are preserved in the merge.
The `forgery/` fixture is a separately authored reproduction of Core's reported
private-constructor bypass. Its runner extracts the exact historical Surface
compiler, uses a real checked Core query and compares both call modes with the
corrected compiler. The literal outputs 42, 7 and 63 identify successful old
admission, not accepted language behavior. Current refusal must leave existing
output and map files untouched. At `2361978b`, the old compiler returns all
three values under Reference and both native compilers in each call mode; the
current compiler refuses both modes at the forged declaration. This is six
Reference and twelve native old-admission observations, plus two current source
refusals. It demonstrates a Surface opacity defect, not a native memory fault.

An independent older inference defect is repaired separately at `a4bfc72c`:
private inference cannot invent owner parameters after the signature checks.

The [independent larger-of-two packet](peer/README.md) preserves the peer's
unaltered caller, literal 192-case tape, original observation streams and portable
receiver. The author supplied the rule and source; the technical director later
expanded its input grid. Its original evidence remains attributed; the separate local receiver below
repeats the unchanged caller and case tape.
The original 32 vector allocation cases remain a separate, unchanged oracle.
The `guarded/` caller additionally reaches a public edit helper in another module
and a private finalizer on a modeled trap. Local qualification compares these programs through real Core admission,
Reference and native output.

## Local receiver evidence

At source/tool revision `7d5a76c4`, each of Clang and GCC passes **128 Reference /
384 native observations** for the original vector library client and imported
edit-helper trap client. All 32 original allocator cases repeat in each mode,
including values, denied allocation, relocation, release counts and untouched
trap outputs. Eight admitted wrong-policy controls per compiler produce the
expected counterexamples; all four sanitizer execution logs per compiler are empty.

The unchanged independent client separately passes **384 Reference / 960 native
calls**, including 192 sanitized shared-mode calls. All seven observation streams
match the original peer records byte for byte. This is a local replay of that
finite corpus, not an additional blinded agent cohort.

The [retained report](../../../../docs/spec/results/surface-opaque-resource-modules.json)
contains source/tool pins, literal observations, command receipts, controls and
the before/after forgery receiver. `evidence.py` checks it against the unchanged
oracles and original peer streams. Tests reject altered values, missing calls,
lost allocation duties, sanitizer output and unrelated source rejections.

Two failed harness attempts remain separate: the peer receiver selected Lean's
bundled Clang without its standard headers, and the first forgery receiver used
a C export name without the required `vive_` prefix. Absolute host compiler paths
and a corrected observer symbol resolved them without changing a value oracle.
Generated Core/C and binaries remain ignored build artifacts.

The [renderer reconciliation](../../../../docs/spec/results/surface-opaque-resource-reconciled.json)
at `17b49943`, using tools rebuilt from merged Core `5a06bc78`, admits all
44 generated programs and reproduces the exact C inputs compiled in those
receivers. The checked provider query is unchanged. This compares rendered
inputs after Core's sparse-drop and foreign-name changes; the native executions
retain their original revisions and are not claimed as fresh runs.

```sh
python3 surface/tests/collections/opaque/evidence.py \
  --check docs/spec/results/surface-opaque-resource-modules.json
```

For the supplied peer runner, pass absolute host compiler paths; its Lake PATH
prefix can otherwise select a bundled Clang. Read its documented toolchain and
case-provenance limits before repeating the run.

The [local source recount](../../../../docs/spec/results/surface-opaque-resource-source.json)
at `d0fd2f2f` charges this library and vector client **460 tokens**, versus 451
for the qualified self-contained Surface program and **377/376** for the strongest
handwritten Core control (cl100k/o200k). Complete closures are 2,130/2,132 versus
Core's 2,047/2,048. This one-client result loses; the module is a reusable checked
interface, not evidence of compression. See [the accounting boundary](ACCOUNTING.md).

```sh
.venv/bin/python surface/tests/collections/opaque/count.py --output /tmp/vive-resource-counts.json
```

The reported three-client saving is 1,068 to 864 authored tokens, counting the
shared library once; one client instead grows from 436 to 460. These are peer
counts pending recovery of the exact comparison inputs. The retained independent
packet uses a different, 166-token private-finalizer library; counting it as the
137-token original library would hide a real source boundary. These are not a
comparison with the strongest Core controls
or a whole-agent cost result. Neither minimum 2x gate is met. Anchored operation
states, split owner results, asynchronous finalization and host-owned resource
transport remain separate work.
