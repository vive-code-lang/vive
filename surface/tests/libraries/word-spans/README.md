# Read-only word inputs

The base normal development connector accepts **one read-only word span**:
`view input:Words`. It forwards existing Core storage synchronously, with
unsigned 64-bit elements and an **element count**. Source scalar domains follow their separately checked declarations, including
the full-word numeric profile. A selected scalar result must satisfy its declared domain;
there is no implicit input scan or narrower element promise.

Later extensions add [checked helper windows](helpers/README.md),
[window-library aliases](window-forwarding/README.md) and
[provider-free scalar reads](values/README.md). Their qualifications remain
separate from this original whole-root corpus.

This bounded connector is qualified for [#303](https://github.com/vive-code-lang/vive/issues/303).
Production syntax, generic collections, mutable/escaping views and broader
resource composition remain open. Read the [design rationale](../../../../docs/research/readonly-word-spans.md),
[frozen Source contract](SOURCE.md) and [normative rule](../../../spec/SPEC.md#s-library-004).

```vive
module word_source;
pub domain I=0..4294967295;
pub domain V=0..4294967295;
pub sum Reply {Err,Ok(V)}
read_at(view words:Words,index:I)->Reply;
pub run(view input:Words,index:I)->Reply{return read_at(input,index);}
```

`Words` is builtin only when unshadowed. Domains, sums, resources and imported
nominal names retain their identities. Acyclic helpers may forward the same
root; storing, returning, rebinding, slicing or mutating it is outside this
profile. Builtin Bytes/Words mixtures reject across the entire checked Source
graph, including unreachable imports. Core declaration neighbors do not select
Source view kinds. Existing Bytes/scalar APIs and raw refusals remain intact.

## Qualified flow

| Gate | Actual checks | Source revision |
| --- | --- | --- |
| Source admission | 72 Source/provider jobs, 82 emitted Core admissions, 23 unchanged raw refusal codes | `7032bfe04` |
| Functional execution | 160 Reference / 954 native observations; eight foreign-authority refusals | `7032bfe04` |
| Physical host boundary | 180 native observations, six emitted admissions, four foreign-authority refusals | `7032bfe04` |
| Imports, context and both editors | 64 Reference / 384 native observations; eight stale, three invalid-edit and eight target refusals | `2aef2892f` |
| Admitted counterexamples | Eight changed Core graphs and two Source edits; ten Reference / ten native witnesses | `2aef2892f` |

Core tools were actually rebuilt at `7936fc668`, including Jeff's shared-borrow
lowering `3599b2de7`. All 812 build targets passed. Later receiver-only repairs
preserve those compiler/Core inputs. The [receipt index](../../../../docs/research/results/readonly-word-spans/summary.json)
records exact full revisions and commands; the [build receipt](../../../../docs/research/results/readonly-word-spans/core-build.json)
is retained separately. The original implementation passed all 1,152 then-current
Python tests; the final forty Word-span component/evidence groups pass under
ordinary and optimized Python. Paired conformance separately passes 226 Core
fixtures, 23 bounded oracle inputs, 47 native storage programs and four Rust-host
inputs; these do not replace the Source-specific gates above.

The functional corpus has **80 histories across 22 programs**, replayed through
two requested call strategies. These are not 160 independent oracles or a proof
of independent lowerings. Native functional/editor checks use O0, O2 and
ASan/UBSan, with live read-only storage against both guard-page placements.
The scalar-only selection has no span and uses its own observer path.

The [admitted counterexamples](mutations.json) remove selected success/error
payload guards, erase a nonzero error field, confuse element counts with bytes,
and move a later scalar effect before the first effect. Every changed graph
must first pass Core checking. O2/right-placement native witnesses match the
literal wrong predictions; the Source ordering edit keeps Reference values
unchanged while changing the exact native trace. Refusals, crashes and tool
errors never count as semantic detections.

## Outcomes and host duties

For input `[7,256]`, selecting seven into a `0..255` result can succeed;
selecting 256 traps after the provider's effects. A provider may inspect 256 and
return seven. Ignored success/error results still execute their selected guards.
Ordinary Source errors, entry/argument/result domain traps, Core Fault and host
preflight refusal remain distinct in the independent tapes.

Source errors publish tag zero and their active payload through a successful
Core host wrapper. Direct Core host refusal publishes no words, even when an
internal procedure retains an error field. The earlier
[explicit observation correction](observation-corrections.json) and
[manual error adapter](error-observer.vive) retain that distinction.
Reference Fault text is checked against a frozen source procedure/location and
its checked lowered identity. The native Boolean ABI does not expose that text.

The [host plan](host-native.json) covers null/empty input, nonempty alignment,
count/address overflow, null outputs, conflicting aliases, adjacent outputs,
read-only guarded memory and exact effect prefixes. The
[incoming-Core review](host-core-review.json) records unchanged pre-body guards;
actual generated wrappers and authored ABI declarations are checked too.
Linux x86_64 integer-to-pointer probes are selected-target evidence.
Initialized readable backing and its lifetime, aligned writable outputs, and
host/provider nonmutation during the call remain caller/provider duties.
Range checks and `const` do not establish those duties.

## Reproduce

Use clean guarded dependencies and fresh ignored directories. The current
Source compiler is `./surface/vive`; root `./vive` remains the numeric control.
Build Core's three tools first and record the actual build revision.

```sh
cd core
/path/to/core/lake build vive nativeC declarations
cd ..
.venv/bin/python surface/tests/libraries/word-spans/run_runtime.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --candidate PATH_TO_PASSING_CANDIDATE_REPORT \
  --artifacts .local/word-runtime
.venv/bin/python surface/tests/libraries/word-spans/run_host.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --correction-freeze c93018c91 --core-review-freeze 7936fc668 \
  --artifacts .local/word-host
.venv/bin/python surface/tests/libraries/word-spans/run_tools.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --editor-freeze 192bed067 --artifacts .local/word-tools
.venv/bin/python surface/tests/libraries/word-spans/run_mutations.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --runtime .local/word-runtime/report.json --artifacts .local/word-mutants
```

The candidate receiver is `check_source.py --phase candidate`; it needs the
original passing baseline report and `--source-freeze a90fe09f6`. Receivers
check exact Git/frozen inputs and reject stale tool sources. A newer Core
implementation needs deliberate review and matching tools. Decompress retained
reports outside the source tree; the mutation receiver additionally requires
its runtime's retained source/input artifacts, not just its compressed report.

## Receipts and corrections

Download the complete [Source baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/source-baseline.json.gz),
[fresh candidate](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/source-candidate.json.gz),
[runtime](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/runtime.json.gz),
[host](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/host.json.gz),
[tools](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/tools.json.gz) and
[mutations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/mutations.json.gz).
The earlier [Core-only preparation](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/core.json.gz)
passed 43 direct/five adapter Reference observations and three byte-binding
refusals; it is not relabeled as Source/native evidence. The
[initial candidate](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/source-candidate-initial.json.gz)
retains its earlier Core pin.

Four failed receivers remain separate from qualification:

- [Runtime 01](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/runtime-failed-01.json.gz)
  rejected an invalid authored provider mask before Source execution. The
  [explicit effect correction](effect-corrections.json) preserves original text,
  values and traces.
- [Runtime 02](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/runtime-failed-02.json.gz)
  stopped at an imported Fault-name projection after 64 Reference/384 native
  observations. The repaired observer keeps exact text and checked source anchors.
- [Tools 01](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/tools-failed-01.json.gz)
  rejected a test clone's absolute import. Relative rebasing preserves its exact
  provider identity.
- [Tools 02](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/readonly-word-spans/tools-failed-02.json.gz)
  exposed existing-destination preflight priority. The
  [explicit correction](tool-corrections.json) preserves `S_OUTPUT_EXISTS` before
  planning; an absent destination independently requires `S_EXPORT_GROUP` for Words.

The original behavior/Source/effect expectations precede implementation; later
shape, host, editor, holdout and mutation controls state their informed provenance.
Receipt validators reject incomplete commands, changed literal outcomes, lost
Fault anchors and false passing headlines, including under optimized Python.
They check consistency, not external execution attestation. No general native
proof, universal no-copy guarantee, speed, binary-size or minimum whole-agent
2x claim follows from this finite connector qualification.

Completed owned qualification executables were [retired](../../../../docs/research/results/readonly-word-spans/cleanup.json):
256 files, 173,948,928 allocated bytes recovered. Sources, input tapes and
reports remain; active Core tools/cache are retained for continued development.
