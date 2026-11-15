# Imported public effect bounds

A public function that calls code requiring `spawn` must declare `!{spawn}` whether its module is checked directly or imported by another module. Before the fix, an importing entry with its own spawn permission could hide a missing declaration in a dependency. The linker now retains the function's original source visibility so the checker enforces the same public bound in both places. Private helpers can still infer their requirements. [Fix](https://github.com/vive-code-lang/vive/commit/34358e6d3)

The original ten CLI checks produced five admissions and five `S_EFFECT` refusals. All 23 focused tests passed in normal and optimized Python. The two valid worker APIs and four emitted Core programs matched their earlier outputs byte for byte. A second public CLI check used a two-hop private call chain and exercised four declarations both directly and through an import. The omitted and explicitly empty public declarations both refused. The declared public and inferred private variants both passed. [Original qualification](QUALIFIED.json)

## Full Surface regression

Both platforms ran `./dev check surface` on the same [merged revision](https://github.com/vive-code-lang/vive/commit/df9c82e62646e32eb0c9d175fdb2e059da879b0b) with CPython 3.12.13 and tiktoken 0.12.0. Each checkout stayed at that revision through process exit.

| Host | Discovered | Passed | Skipped | Unittest time | Command exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64 | 2,803 | 2,803 | 0 | 611.669 s | 0 |
| macOS arm64, M5 Max | 2,803 | 2,765 | 38 | 364.925 s | 0 |

The earlier 2,796-test Linux run covered the public-worker implementation before this fix. Its results remain with the [public-worker qualification](../../concurrency/public-workers/QUALIFIED.json). The [full-suite receipts](../../../../docs/artifacts/inventories/surface-imported-effects-full.json) include both new test logs, the process statuses, and the before/after results for the eight additional CLI checks.

```sh
python3 scripts/artifacts.py restore surface-imported-effects-full --from release
```
