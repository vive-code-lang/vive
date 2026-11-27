# Bounded signed scalar domains

```vive
pub domain Balance = -1000..1000;
pub adjust(value:Balance, delta:Balance)->Balance { return value + delta; }
```

Negative-bearing domains carry mathematical signed values over the existing
uint64 Core ABI. Nonnegative domains retain unsigned meaning. Every arithmetic
intermediate checks its declared domain; cancellation cannot rescue a failure.
Negation, addition/subtraction, comparisons, conversions and pure helpers are
admitted by the initial slice. Later qualified slices below add operators and
bounded composition. No built-in width-named type or numeric default is added.

The current signed feature map is:

| Slice | Status and boundary |
| --- | --- |
| [Products](product/README.md) | Qualified; carrier and nominal overflow checked, including portable multiplication. |
| [Division/remainder](divmod/README.md) | Qualified; truncation toward zero, dividend-signed remainder and selected-result checks. |
| [Bitwise](bits/README.md) | Qualified; eager operands and signed nominal bounds. |
| [Shifts](shifts/README.md) | Qualified; arithmetic right shift, checked left shift, independent count0..63 guard. |
| [Copyable records](records/README.md) | Qualified; signed/unsigned/Bool leaves, nested snapshots and existing word-leaf transport. |
| [Copyable outcomes](outcomes/README.md) | Qualified; active payload bounds, inactive zero padding, matching and exact-error propagation. |
| [Scalar count loops](counts/README.md) | Qualified; existing full nonnegative endpoint range; the initial scalar gate is retained. |

[Copyable count-loop state](copyable-counts/README.md) separately composes records
and outcomes with existing count rules. Signed resources/providers/host/views
remain excluded. These finite gates do not establish the minimum whole-agent token
result, performance superiority or a native compiler theorem.

Try the frozen example from the repository root:

```sh
./surface/vive run surface/tests/numeric/signed/source.vive --entry add --inputs '[-5,2]'
./surface/vive run surface/tests/numeric/signed/source.vive --entry identity --inputs '["-9223372036854775808"]'
./surface/vive emit-core-export surface/tests/numeric/signed/source.vive --entry add --calls shared
```

The first result is `{"status":"ok","value":-3}`. Unsafe-magnitude JSON integers
use canonical decimal strings; native parameters and raw Core observations remain
unsigned words. A negative semantic input is distinct from a high unsigned input.
Explicit conversion never silently reinterprets one as the other.

[Contract](CONTRACT.md), [20 manual histories](CASES.json),
[separate refusal forecasts](NEGATIVES.json), [legacy adoption](ADOPTION.json)
and [independent receiver](check.py) retain the evidence boundaries. Original
histories were frozen at `4fb35371d` before production. Refusal forecasts were
independently written during implementation, before target refusal execution.
First Source and full-suite failures are retained; original unsigned fixtures and
expected values stay unchanged. Current qualification status is in
[STATE](../../../STATE.md). A reduced-width overflow-algebra check is supporting
review evidence, not a proof or a target run.

The [signed predicate pilot](../../../../docs/research/math-corpus-coverage/experiments.md#qualify-a-signed-predicate-against-its-checked-export)
adds an all-input theorem for the projection of `a > b` and finite
checks of the actual inline and shared exports. It does not requalify
other signed slices or prove native execution.

Implementation `202f51d84` passes20 CLI development observations and30 Core
admissions. The first broad suite found three negative-position admissions;
`9f463f9d3` restores the original refusals and passes the full1,962-method suite.
The subsequent informed negative-shift-count fix `6ca2802a3` passes53 focused
methods normally and under optimized Python. Receiver `9dd8ce3bc` is committed;
full fixed-revision native qualification passes at `fdb4f5184`. Both specs D163/C174
check against the unchanged historical Core source lock.

[Independent qualification](QUALIFICATION.json):184 expected command statuses,
runner/supervisor0. Original20 histories produce20 mathematical CLI,40 raw-word
Reference,80 pointer native and80 generated-header value-root observations.
Six static and four wire refusals plus six historical scalar/Bool assertions stay
separate. All161 compiled project import identities are unchanged; prebuilt Core
build provenance remains unknown. Twelve own ELF outputs were retired, recovering
262,144 allocated bytes. [Verified raw retention](../../../../docs/research/results/signed-scalar-linux.json)
has225 members and passes download/restore/saved inspection. No timing/deployment,
native theorem or whole-agent gain follows.

The maintained receiver pins each of the four later Source-only adoptions to
its original frozen refusal. It requires Core output for those four, keeps the
two remaining static refusals and four wire refusals separate, and does not add
numerical histories. A historical prebuilt Surface executable reproduced that
partition, and retained generated C reproduced all 160 native observations.
Neither check qualifies the current compiler; live replay needs a matching
Lean build.
