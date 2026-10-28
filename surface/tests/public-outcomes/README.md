# Public typed outcomes

Status: implemented and qualified at `8e9c8718`, using coherent Core tools
built at `06a1e940`. Clang and GCC each pass **182 Reference and 546 native
observations**, eleven source refusals, three standalone refusals, four historical
promotions and six admitted mutation controls. Both inline and shared emission
run at O0, O2 and ASan/UBSan; all 56 sanitizer execution batch logs are empty.
The [retained evidence](../../../docs/spec/results/surface-public-outcomes.json)
keeps literal observations, command records and failed attempts. This finite
qualification is not a native-correctness proof or a token-efficiency result.

The independent [contract](PROTOCOL.md), 79 literal cases, eleven refusal
witnesses and four historical promotions were frozen at `7ab539a4`, before
compiler edits. `34ccf770` corrects only the filename expectation for two legacy
import-free diagnostics; codes and behavior remain unchanged.

After merging Core through `c134a37d`, coherent tools built at `d3b571f7`
re-admit all 28 main/promotion exports and pass the same 182 Reference
observations. Every generated Core and C file is byte-identical to the original
qualified artifact. The [separate reconciliation record](../../../docs/spec/results/surface-public-outcomes-reconciled.json)
is a Reference replay and emission comparison, not a new native run.

The original reconciliation used a local, uncommitted driver. The maintained
[replay tool](reconcile.py) exposes that procedure with explicit input/artifact
paths and independently checks the old observations against the frozen corpus.
Supply the raw successful qualification report and its retained Core/C files:

```sh
python3 surface/tests/public-outcomes/reconcile.py --lake /path/to/pinned/lake \
  --core-tools-built-from FULL_BUILD_COMMIT --prior-report /tmp/qualified.json \
  --prior-artifacts /tmp/qualified --artifacts /tmp/reconciled \
  --report /tmp/reconciled.json
```

Artifact custody remains a runner obligation; equality is not attestation. The
[committed-writer reproduction](../../../docs/spec/results/surface-public-outcomes-reproduced.json)
at `6235ea7f` passes the same 28 byte comparisons and 182 Reference observations,
using the same `d3b571f7` Core tools. The earlier record remains unchanged.

Later [physical-effect holdouts](effects/README.md) add 248 Reference and 744
native observations per compiler, including a delayed guard detected only by
the file-event observer. They retain all earlier public-input cases separately.

The first Clang/GCC replay attempts remain failed at the fourth promotion:
its original `[2,1,3]` input contains error code 3, outside the preexisting
`outcomes.Code = 0..1` declaration. The compiler's trap agrees with that contract;
the fixture had incorrectly expected a returned pair. Keep that input as a
trap, and add valid Pair(1,0) and Value(7) boundaries as later holdouts. This
corrects the oracle from the unchanged source contract, not from a desired
implementation result. The original 79-case cohort remains unchanged.

Public functions use existing Result and named-sum annotations. Imported policies
can accept the complete typed value, preserving nominal domains, copy semantics
and closed API retrieval. No policy keyword, match expression, runtime outcome
object or public owner is added. Source and whole-agent token effects remain
unmeasured.

Callable exports flatten input words in parameter order and validate the declared
tag, selected payload domains and zero inactive padding before executing the
body. Invalid or unused malformed inputs trap without publishing any output.
Standalone execution remains scalar-only. See the frozen protocol for exact
limits and actual Surface → Core → Reference/native checks.

```sh
python3 surface/tests/public-outcomes/replay.py --lake /path/to/pinned/lake \
  --cc clang --core-tools-built-from FULL_BUILD_COMMIT \
  --artifacts /tmp/vive-public-outcomes-clang --report /tmp/vive-public-outcomes-clang.json
```

Use committed, unchanged source and fresh artifact paths. Repeat with GCC.
Qualification includes both call strategies, O0/O2/ASan+UBSan, all frozen
observations, explicit promotions, located refusals, standalone refusals and
admitted tag/padding/argument mutations. Initial failed attempts stay separate.

An authorized read-only Opus 5.5 max-effort review recommended deriving imported
provider declarations instead. The live checked query at `06a1e940` exposes word
types and custody for this provider, but no Surface numeric bounds, nominal error
domains or chosen trap finalizer. Those semantic contracts cannot be inferred
from a word signature. Keep them explicit; do not treat a proposed derivation
as available metadata or ask Core to guess client semantics. Public outcome
interfaces expand ordinary checked composition while that separate question
remains open.
