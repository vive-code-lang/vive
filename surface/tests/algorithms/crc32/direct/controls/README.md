# CRC32 code and data size on Darwin arm64

The direct and provider-backed Surface programs both select Core's linear byte
fold at the speed setting. Apple Clang 21 emits exactly the same 16,384 lookup
bytes for each standalone O3 export as for the concise Core stdlib adapter.
The direct Source changes the executable instructions slightly. How the two
public entry points are linked matters more for the size of this library.

## One exported entry

These are complete linked Mach-O arm64 libraries from Apple Clang 21 on the M5
Max. Each implements the same full pointer ABI and publishes both the tag and
checksum. Sizes are bytes. The Surface rows use the inline call request.

| Entry and implementation | O3 text | O3 library | Oz text | Oz constant data | Oz library |
|---|---:|---:|---:|---:|---:|
| Whole, concise Core stdlib | 596 | 33,360 | 276 | 1,024 | 16,864 |
| Whole, provider-backed Surface | 528 | 33,328 | 336 | 0 | 16,832 |
| Whole, direct Surface | 532 | 33,328 | 304 | 0 | 16,832 |
| Window, concise Core stdlib | 628 | 33,360 | 316 | 1,024 | 16,864 |
| Window, provider-backed Surface | 664 | 33,360 | 384 | 0 | 16,832 |
| Window, direct Surface | 668 | 33,360 | 340 | 0 | 16,832 |

The shared Surface call request adds 100 O3 instruction bytes to the whole
entry for each program. Window and Oz instruction sizes match the inline
request. The two direct entries save 32 and 44 instruction bytes at Oz. File
alignment absorbs those changes in these individual libraries.

## Two real public exports

The receiver compiled and called both public symbols in each linked library.
The constant section of the ordinary and ThinLTO builds contains two consecutive,
byte-identical copies of the same 16 KiB table. Core renders a local constant
array inside each generated fold. Full LTO and one grouped C translation unit
each retain a single copy. The grouped build uses Core's existing
`nativeC export-local` and charges the two public ABI adapters. The group can
also be built without LTO.

| Apple Clang O3 link | Table bytes | Core stdlib library | Provider-backed Surface library | Direct Surface library |
|---|---:|---:|---:|---:|
| Separate translation units | 32,768 | 49,984 | 49,952 | 49,952 |
| Separate units, ThinLTO | 32,768 | 49,984 | 49,952 | 49,952 |
| Separate units, full LTO | 16,384 | 33,392 | 33,392 | 33,392 |
| Grouped C, ordinary link | 16,384 | 33,536 | 33,472 | 33,472 |

With ThinLTO, the linked provider-backed and direct Surface instruction bytes
also match exactly. With full LTO those programs each use 1,120 instruction
bytes, with some different instructions. At Oz, separate translation units
give 720 versus 644 instruction bytes for the two Surface programs and a
16,928-byte library in either case. These are kernel and wrapper sizes.
The study did not time calls, compile time or a complete application.

## Inputs and checks

All runs used freeze [03f9f5244](https://github.com/vive-code-lang/vive/commit/03f9f524480d0a6db56daa6be6e025549e55e026),
macOS 26.7.3 arm64, Lean 4.19 and Apple Clang 21.0.0. The original
[Core adapter](../../direct-core.vive) ran first. The other arms used the normal
Surface CLI in both requested modes. Whole and window APIs matched the exact
frozen documents, including fingerprints. The provider-backed CLI selected the
real Core provider and compiled declaration query. The direct CLI needed only
the Source and entry. For source accounting, the public wrappers and imported
bodies occupy 570 authored bytes for direct Surface, 1,460 for provider-backed
Surface (1,239 Source plus 221 provider), and 2,194 for the Core adapter and
its transitive stdlib imports. These counts depend on formatting and include
reusable library code. They measure neither author effort nor agent tokens.

The same 16 original lawful/window histories supplied every check. Across the
Core control and four Source routes, there were 80 Reference and 240
single-export native observations at O0/O3/Oz. The two ordinary linked entries
added 160 native observations at O3/Oz. ThinLTO, full LTO and grouped C added
144 on the Core and inline Source arms. Every native receiver checked both
output words, the complete input backing and neighboring canaries. Three
invalid windows preserved both output sentinels. The two historical simulated
provider refusals belong to the original client.

The first Core Reference collection succeeded, but the observer expected an
absent Fault to serialize as false. Its actual JSON value was null. The first
grouped export request also used an internal symbol lacking the required
`vive_` prefix. The retained attempts preceded the receiver corrections.
No program, CRC expectation, API or compiler changed. After saved verification,
114 owned objects and libraries were retired.

The [release packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/crc32-direct-darwin-20261113.tar.gz)
contains the roots and dependencies, all command lines, loops reports, API and
runtime observations, section contents and disassembly. Replay the saved
comparisons with

```sh
python3 scripts/artifacts.py restore crc32-direct-darwin --from release
root=.research-cache/evidence/pattern-in-scope/crc32-direct-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```

## Importing both named Core roots

The ordinary single-entry Source CLI emitted `0-whole.vive` and `1-window.vive`
with public Core names `bundle_entry_0` and `bundle_entry_1`. An `exports.vive`
containing two import lines passed Core checking. The same two-entry
`nativeC export-local` consumer then produced both workers in one C unit.
It required neither a common authored CRC worker nor separate package linking.
The ordinary grouped Source command had not yet admitted views at this revision.
This run exercised the actual import layout through the named single-entry CLI.

At `741a4a892`, each route passed all 16 original calls with full sentinel
and backing comparisons. Apple Clang O3 kept exactly one 16,384-byte table,
byte-identical to the standalone direct export. The linked inline library used
1,196 instruction bytes and occupied 33,472 bytes. The shared request used
1,300 instruction bytes and occupied 33,536 bytes. Both preserved the two
public C symbols. The [imported-bundle packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/crc32-imported-bundle-20261113.tar.gz)
includes both Core bundles, the external forwarding signatures, and raw sections.

```sh
python3 scripts/artifacts.py restore crc32-imported-bundle crc32-direct-darwin --from release
base=.research-cache/evidence/pattern-in-scope
python3 -O "$base/crc32-imported-bundle-20261113/review_saved.py" \
  "$base/crc32-imported-bundle-20261113" "$base/crc32-direct-darwin-20261113"
```
