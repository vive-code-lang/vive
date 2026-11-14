# Native multi-entry library contract — frozen before implementation

Owner: Shahzad / Codex-NativeGroupCases. Integration owner: Root Codex.
This packet is a proposed bounded S4 packaging capability, not an implemented or
qualified command. Author before production changes; review and commit the packet
before beginning production edits. No target compiler or native runtime was used
to derive these expected answers.

## Selection and unchanged boundaries

Add explicit `build-lib FILE --entries increase flip choose at --output NEW_DIR`.
One to eight distinct public ASCII identifiers select entries in order. Group
mode cannot combine `--entry` or `--export-name`, and initially refuses explicit
Core providers. A single selected item still uses the explicit group manifest;
the existing `--entry` path retains its old manifest, default symbol, header and
behavior. Other commands reject `--entries`.

Reuse the existing whole-graph Source-only export-group gate, including readonly
Bytes/Words and closed scalar/outcome values. Validate every selected entry before
any products. An unused unsupported declaration must not escape checking. No
owners, operations, host/mutable inputs, native record ABI or provider grants.
Selecting functions does not make dependency-private functions public.

Symbols are `vive_<entry>`; headers are `<symbol>.h`. Reject case-insensitive
symbol/header collisions before tool execution (for example `read` and `Read`).
Use Core's generated value-root header for each root; never reconstruct the ABI
from Source types or emitted C. Each returned struct's `ok` distinguishes a
normal return, including Err0, from a trap. Inspect payloads only when `ok` is true.

## One library, complete contracts

Use the existing named-root bundle (`bundle_entry_0`, etc.) and ordinary Core
imports. Core admission covers the complete importing module. One nativeC
`export-many` request uses distinct C symbols and a value-root flag for each.
Compile the generated units against their corresponding generated headers into
one `libvive.so`. Header checking must remain active for every translation unit;
combining generated headers in one private compilation umbrella is acceptable.

The output carries per-entry generated headers and complete canonical Source
APIs, plus Vive license/notices and the final manifest. The group output adds an include-only `vive.h` convenience header. Generated
per-entry headers are unchanged. The manifest shape is:

```json
{
  "schema_version": 1,
  "status": "built-native-library-group",
  "header": "vive.h",
  "library": "libvive.so",
  "entries": [
    {"entry":"increase","symbol":"vive_increase",
     "header":"vive_increase.h","api":"vive_increase.api.json",
     "fingerprint":"<existing canonical Source fingerprint>"}
  ],
  "source_revision":"<complete original Source graph revision>",
  "calls":"inline",
  "optimization":"2",
  "files":{"<distributed member>":{"bytes":0,"sha256":"<actual bytes>"}}
}
```

This mapping reuses existing fingerprints and ABI definitions. Include all selected
APIs and distribution members in the manifest; do not silently reuse a single
entry's API for the group. The include-only umbrella header declares no second authored ABI. Do not ship intermediate Core/C units as required runtime.

Preserve exclusive destination creation, original graph freshness, manifest-last
completion and cleanup of only the publisher's owned prefix. Root and imported
Source mutations during compilation must prevent completion. Existing files,
directories and symlinks remain untouched. Failure after one C product must not
publish a partial completed library. This is not directory-atomic/crash-durable
publication or a promise against arbitrary filesystem actors.

## Independent behavior and failure controls

`plain.vive` exports scalar addition, Bool complement, tagged Result (including
Err0), and indexed readonly bytes in one graph. `plain.c` asserts sixteen manual
calls with input/output-domain traps, non-Bool input, indexed bounds, empty input
and unchanged byte canaries. It includes the four actual generated headers.

`modules/entry.vive` and `modules/values.vive` add a private dependency helper;
`modules/consumer.c` asserts six manual calls through two public roots. Repeat
both graphs under inline/shared and O2/Os as bounded route comparisons, not new
independent histories. Before claiming a pass, inspect actual process exits and
saved command/report summaries. Preserve the first failure, even if it reveals
an invalid fixture assumption; correct the fixture separately without weakening
the checker or changing numerical oracles to match emitted behavior.

`CASES.json` freezes all 22 assertions and the negative matrix. The admitted
wrong-entry control swaps the two module roots' C-symbol mapping; each carries
one word input/output so the existing ABI remains coherent. The unchanged
consumer must fail. Other controls cover selection bounds, visibility, filename
collisions, argument conflicts, unsupported complete graphs, destination refusal,
CC failure and root/dependency staleness. Reuse existing #403 publication controls
explicitly rather than counting them as new histories.

## Limits and comparison policy

This adds a usable packaging workflow over existing exports. Multiple functions
in one shared library do not establish cross-root sharing, faster compilation or
smaller complete deployments. Compare against the existing strong control that
already compiles all selected C units into one library with matched flags, not
against several libraries. Preserve the earlier export-group backend findings:
C-export batching reduced one stage, complete cost gains were small/mixed and
library sizes were unchanged. Any new performance/size claim requires a separate
matched measurement; whole-agent token cost and native refinement stay open.
