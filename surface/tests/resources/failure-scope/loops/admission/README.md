# Normal failure-cleanup loops

The standalone/private loop candidate now passes its frozen public-tool,
Reference/native, revision and artifact gates. The paired-reference update is
still pending, so these records are **candidate qualification**, not a published
language release. The [proposal](PLAN.md), [case manifest](cases.json) and
[semantic delta](SPEC_DELTA.md) retain the narrow boundary and remaining work.

## What ran

| Gate | Actual evidence | Limit |
| --- | --- | --- |
| Normal source | 116 Reference / 348 native observations over the original reader, malformed cleanup errors and narrow/shadowed/nested-return holdouts | One private synchronous owner acquired outside the loop; both policies and both emitters |
| Independent controls | 80 Reference / 240 native observations from unchanged explicit cleanup source | Fresh tools and physical-file observer; no oracle generated from Surface output |
| Admitted wrong programs | 12 Reference / 36 native observations over wrong break, shadow and nested targets | All three native profiles detect the intended value difference while cleanup remains identical |
| Public tools | 96 commands: 60 admitted operations, 36 refusals, 40 emitted Core/map files | Check, selected API, context, revision inspection and both callable strategies; no output publication on refusal |
| Revisions and grants | 68 commands / 20 groups | Valid authored-body edit, stale retry, changed private helper/provider and same-bytes provider retarget; exact foreign grant required |
| Additional refusals | Both policies reject pending duties, private-operation mixtures, retained finalizers and mismatched finalizer error domains | The retained-finalizer provider itself passes Core; no earlier invalid fixture is counted |

Native modes are `-O0`, `-O2` and fatal ASan/UBSan. The Reference provider is a
separate scripted model; native observations use real temporary files. These
finite histories do not prove termination, arbitrary protocol coverage, native
fault cleanup, cancellation or a Surface/Core refinement theorem.

The normal runtime/tool records retain source `f37c50a4` and Core tools rebuilt
from `a9a2756d`. Fresh explicit controls use receiver `8137b396`; the guarded
compiler, runtime and observer sources are identical. Freshness uses `161288f5`.
The complete [runtime records](../../../../../../docs/research/results/module-failure-loops/normal/runtime.json)
preserve the individual Git pins and every process receipt. Runtime archives
intern repeated fields losslessly. Failed setup runs remain private failures;
they are not included in the passing records. The historical
[closed-loader report](../../../../../../docs/research/results/module-failure-loops/normal-prechange.json)
remains unchanged, including non-admitting editor recovery.

## Artifact result

All eight matched `-O2` artifacts pass the no-text-regression gate against fresh
explicit controls. Text changes range from unchanged to 32 bytes smaller.
**Every complete ELF remains 16,336 bytes**, with identical dependency sets.
This is not a smaller complete deployment, a runtime speedup or the whole-agent
minimum 2× efficiency gate.

| Policy / calls | Main text: explicit → normal | Early text: explicit → normal |
| --- | --- | --- |
| keep / inline | 2,369 → 2,369 B | 2,081 → 2,081 B |
| keep / shared | 2,385 → 2,369 B | 2,113 → 2,081 B |
| replace / inline | 2,353 → 2,337 B | 2,081 → 2,081 B |
| replace / shared | 2,353 → 2,337 B | 2,113 → 2,081 B |

## Reproduce

Build current Core tools first. Use fresh artifact paths and record the actual
build revision; do not relabel an older executable as the current source.

```sh
.venv/bin/python surface/tests/resources/failure-scope/loops/controls.py \
  --normal-scope --lake PATH_TO_CORE_LAKE --core-tools-built-from BUILD_REV \
  --artifacts .local/normal-loop-runtime
.venv/bin/python surface/tests/resources/failure-scope/loops/admission/closed.py \
  --phase normal --lake PATH_TO_CORE_LAKE --artifacts .local/normal-loop-tools
.venv/bin/python surface/tests/cross_layer/normal_loop_tools.py \
  --lake PATH_TO_CORE_LAKE --artifacts .local/normal-loop-freshness
```

Repeat the runtime command with each frozen `--source-suite` in the manifest,
including malformed and wrong-program controls. Use `--admitted-explicit`
instead of `--normal-scope` for the unchanged explicit baseline. Compare those
two qualified baseline directories with
`surface/tests/cross_layer/normal_loop_artifacts.py --explicit DIR --normal DIR --report FILE`.
The artifact comparison runs no new program histories. Python evidence tests
validate the retained reports and reject missing observations, false authority,
accepted stale edits, wrong grants and invented artifact sizes.
