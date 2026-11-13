# Word search on Darwin arm64

The handwritten Core adapter and the public Surface CLI exports for both
`--calls inline` and `--calls shared` returned the frozen
`[tag, lower, upper]` triples on all 16 sorted spans. Each callable native
export preserved every backing word, including words outside the selected
span, and a trailing canary.

| Route | Core Reference | Apple Clang 21 O0 | Apple Clang 21 O3 |
|---|---:|---:|---:|
| Core stdlib adapter | 16 | 16 | 16 |
| Surface inline request | 16 | 16 | 16 |
| Surface shared request | 16 | 16 | 16 |

The cases and adapter were frozen at `4407ed186`. The Core control ran first at
`7e39891f5`. Both Surface routes ran at `dd060675d`, which includes the
Source from `72a4306ed`. The input and Core stdlib search files are identical
at the two run revisions. The M5 Max used Darwin 25.6, the local Lean 4.19
toolchain and prebuilt Core tools. The receiver compiled Mach-O arm64 dynamic
libraries and called their public C ABI through Python ctypes. It compared every recorded Reference
field, including allocation and release counts, and all three output words in each
native run. The six native libraries were retired after observation.

The [Darwin release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/word-search-darwin-20261113.tar.gz)
contains the receiver, frozen expectations, compiler commands, tool versions and
native and Reference observations. Inspect the saved observations locally with

```sh
python3 scripts/artifacts.py restore word-search-darwin --from release
root=.research-cache/evidence/pattern-in-scope/word-search-darwin-20261113
python3 -O "$root/review_search.py" "$root"
```

To replay from the repository root, pass the restored `word_search_darwin.py`
the local Lean 4.19 `--lake`, a scratch `--out` and `--route control` first.
For `--route inline` and `--route shared`, also pass
`--source surface/tests/algorithms/word-search/source.vive --entry bounds`.
The rows above reuse the same sixteen hand-authored answers for each route.
