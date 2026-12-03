# Certificate coverage on a fixed Vive source tree

The reader at [e527382b0b](https://github.com/vive-code-lang/vive/commit/e527382b0bbe81170209f8dd347a00d445a01a65) certified **32,387 of 32,390** concrete standalone entries from [39d12f0573](https://github.com/vive-code-lang/vive/tree/39d12f05736fb8f0f72e9c3e14979df4ac197fbe). The baseline reader certified 32,382. The five additional entries can create and recover their own destination pools. Three entries that borrow an open pool still need a proof in the combined reader. Both compilers certified all 335 package entries and all 947 entries with an explicitly selected Core library.

## Which entries received certificates?

A [certificate](../../../proofs/lean/README.md#what-a-certificate-guarantees) connects the retained source or Core definition, the selected typed graph, and the resource contract for its execution. The result for a completed Reference run requires typed inputs and sufficient storage. In rows with native leaves, each worker implementation must satisfy its provider contract. An explicit library can supply implementations entirely in Core. The last two rows distinguish these cases.

| Source context | Eligible entries | Baseline `39d12f0573` | Candidate `e527382b0b` |
| --- | ---: | ---: | ---: |
| Standalone, no native leaves | 18,265 | 18,259 | 18,262 |
| Standalone, native leaves | 14,125 | 14,123 | 14,125 |
| Package, no native leaves | 276 | 276 | 276 |
| Package, native leaves | 59 | 59 | 59 |
| Client with explicit library, no native leaves | 739 | 739 | 739 |
| Client with explicit library, native leaves | 208 | 208 | 208 |

The [storage reader](https://github.com/vive-code-lang/vive/blob/e527382b0bbe81170209f8dd347a00d445a01a65/proofs/lean/ViveProofs/Execution/Storage.lean) selected `frame` for each of the original 32,382 standalone successes. The `scopedPool` claim requires that all pools are closed initially. It selected `scopedPool` for [`reserve`, `contest` and `scatter`](../../../core/std/tests/sync/destinations.vive), [`group`](../../../core/bench/concurrency/destinations/group.vive) and [`grouped`](../../../core/std/tests/sync/tasks.vive). The last two select native workers and require providers that preserve the pool. The remaining entries are `race`, `launch` and `write` in the [same destination example](../../../core/std/tests/sync/destinations.vive). `race` and `launch` take references to pools, and `write` also takes a reserved ticket. Each has a separate destination ownership claim with its own ticket assumptions.

## Other compiler claims

The compiler reports the theorem and its assumptions separately for each claim. On the 136 standalone roots with worker splits, the claim about ownership and writes during worker execution (`parallelExecution`) rose from **63 to 66**, and `scheduledReturn` from **85 to 87**. All 136 obtained separation and bounds claims, including 20 that require provider assumptions. Every existing positive claim retained its status on the paired inputs.

The candidate introduced [`optimizedGraph`](https://github.com/vive-code-lang/vive/blob/e527382b0bbe81170209f8dd347a00d445a01a65/core/Vive/Compiler/Coverage/Native.lean). It validated 20,616/32,390 standalone entries, 98/335 package entries and 23/947 explicit-library entries. The [theorem](https://github.com/vive-code-lang/vive/blob/e527382b0bbe81170209f8dd347a00d445a01a65/core/Vive/Compiler/Optimization.lean) compares completed serial Reference runs of the selected graph and the graph prepared for native lowering under identical policies and provider replies. It covers the return status, slots, final memory and provider state. Fault locations are erased. This count includes graph pairs with identical instructions. The renderer, C compiler, ABI and real host workers retain their trust assumptions.

## How the cohorts were selected

Each reader used the source and standard library from Git revision `39d12f05736fb8f0f72e9c3e14979df4ac197fbe`. We paired each concrete body by input context, path, optional provider, and procedure name. The counts include private helpers. A procedure can occur in several contexts. The two runs had the same input availability and local entry identities.

- **Standalone.** Of 6,814 tracked `.vive` files, 5,403 admitted through the ordinary loader, including 142 without a local concrete entry. The other 1,411 include rejection fixtures and sources needing a package or explicit provider. The declaration reader proved typing for 5,366 inputs and reported 37 without bodies. The 5,261 inputs with concrete entries contributed 32,390 roots. Each call to `Specification.certify` used the original captured files. The compiler's independent CLI inventory matched all 500,256 baseline claim statuses and first unsupported reasons.
- **Packages.** Of 30 tracked `vive.toml` manifests, 20 loaded directly. Sixteen of those contributed 287 entries. For the other ten, the [fixture recipes](../../../proofs/lean/tools/census_inputs.py) supplied the tracked private numeric candidates in the expected `source.vive` locations and packed the numeric-predicate, Boolean and numeric-scheme archives with the baseline compiler. They contributed 48 entries. Each call to `Specification.certifyPackage` used linked images and retained sources from the editor's package loader. The second run reused the generated files from the first.
- **Clients.** The [metadata rule](../../../proofs/lean/tools/census_inputs.py) associates a source under `surface/tests` with the provider declared by the enclosing JSON object. All 296 pairs matched the [previous cohort](../2026-12-02-formal/README.md#coverage) by both paths. The `--core-library` loader admitted 227 pairs, including two without entries. Its catalog and graph supplied `Surface.select` and `Specification.check`. The 69 unavailable pairs have a diagnostic in the result file.

Each unsupported row gives the first condition the reader could not establish. The probe measures certificate construction and the applicability of individual theorems. Behavior of foreign code and native executions require separate evidence.

## Reproduce

Use the [census runner](../../../proofs/lean/tools/README.md) at [781cc843ee](https://github.com/vive-code-lang/vive/commit/781cc843ee298be8d1ee6b6faa5914f18ce77e04) with Lean 4.19.0, Python 3.12 and the host C compiler. The runs used x86-64 Linux. From a clone containing the three revisions, set up separate checkouts and run the same reader on both. The second invocation uses the original source tree, query list and fixture bytes.

```sh
study=$(mktemp -d)
git worktree add --detach "$study/tool"   781cc843ee298be8d1ee6b6faa5914f18ce77e04
git worktree add --detach "$study/base"   39d12f05736fb8f0f72e9c3e14979df4ac197fbe
git worktree add --detach "$study/after" e527382b0bbe81170209f8dd347a00d445a01a65
tool="$study/tool/proofs/lean/tools/census.py"
python3 "$tool" run "$study/before.tar.xz" --compiler "$study/base"
python3 "$tool" run "$study/after.tar.xz" --compiler "$study/after" --repeat "$study/before.tar.xz"
python3 "$tool" compare "$study/before.tar.xz" "$study/after.tar.xz" > "$study/change.json"
tar -xOf "$study/after.tar.xz" summary.json
```

The [archive guide](../../../proofs/lean/tools/README.md#read-the-results) shows how to extract an individual verdict. The two probes and comparison command exited 0.
