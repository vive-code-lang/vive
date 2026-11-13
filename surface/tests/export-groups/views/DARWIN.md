# Grouped CRC32 and AV1 exports on Darwin

The published CLI at `a9d0c76e7` emitted, checked and linked both real clients
on an Apple M5 Max. For each application and call mode, the receiver used
`emit-core-exports --bundle`, checked the importing Core module, consumed its
two named roots with `nativeC export-local` and called both public C wrappers
from one Apple Clang 21 O3 dynamic library.

| Original inputs through the public symbols | Inline request | Shared request |
|---|---:|---:|
| CRC32 whole and window | 16 | 16 |
| AV1 sized headers, literal headers and windows | 4,417 | 4,417 |

The outcomes matched the independent application records, including all output
words, input backing and untouched output sentinels on invalid windows.
Each CRC library had exactly 16,384 constant bytes. The two named CRC Core
files and the importing module were byte-identical to the earlier
[layout experiment](../../algorithms/crc32/direct/controls/README.md#importing-both-named-core-roots).
The normal command now produces this layout directly.

Nine groups exercised the public command. Across those groups, each entry's
Core and source map matched its ordinary CLI emission byte for byte, and its
API matched the ordinary selected API. A scalar sibling had profile
`scalar-0` alongside the selected readonly Bytes or Words sibling. The group
envelope identifies the existing scalar-0 tool protocol. A scalar domain named
Words also stayed scalar. The mixed builtin Bytes/Words graph failed ordinary
checking with `S_VIEW`. A pure selection in a graph with an unselected mutable
helper failed grouped admission with `S_EXPORT_GROUP`. Neither created an
output directory.

The 74 recorded commands include those two expected refusals. This checks
native correctness for the named artifacts and inputs. It measures neither
execution nor build time. The [Darwin packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/grouped-views-darwin-20261113.tar.gz)
contains manifest, per-entry products, emitted C and complete observed native
rows. Inspect it against the independently restored application observations with

```sh
python3 scripts/artifacts.py restore grouped-views-darwin crc32-direct-darwin av1-sized-header-darwin --from release
base=.research-cache/evidence/pattern-in-scope
python3 -O "$base/grouped-views-darwin-20261113/review_saved.py" \
  "$base/grouped-views-darwin-20261113" "$base/crc32-direct-darwin-20261113" \
  "$base/av1-sized-header-darwin-20261113"
```
