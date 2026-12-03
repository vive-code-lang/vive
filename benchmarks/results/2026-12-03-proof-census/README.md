# Certificate coverage on a fixed Vive source tree

At `9276a79d85`, Lean certified every eligible local body in **5,748 of 5,748 admitted contexts** of the fixed `39d12f0573` source tree. The inventory contains **34,109 concrete entry occurrences**, including **32,390 standalone entries**. The corresponding counts after installing the split application projects at their `aa8ae0b645` benchmark pins are **5,771 contexts and 34,210 entries**. Replaying the compiler's own evolving tree exposed one missing projection for a sparse map update. Its repair brought that tree to **6,507/6,507** standalone certificates. [Fixed sources](https://github.com/vive-code-lang/vive/tree/39d12f05736fb8f0f72e9c3e14979df4ac197fbe) · [Measured compiler](https://github.com/vive-code-lang/vive/commit/9276a79d856e7a5198efba3fe9c7e44da344cb9c)

## Source correspondence and storage

For a completed Reference execution, the combined certificate gives a corresponding execution of the expanded source with the same result and final memory, and proves the selected storage contract. Its premises include typed inputs and enough capacity for the live resources. A foreign worker must implement its model, account for storage and preserve receipts. An explicitly selected Core library can supply all its definitions in Vive. The table groups entries by the presence of a native leaf in the selected graph. [Certificate theorem](../../../proofs/lean/README.md#what-a-certificate-guarantees)

| Source context | Eligible entries | Baseline `39d12f0573` | First `8223665924` | `aa8ae0b645` |
| --- | ---: | ---: | ---: | ---: |
| Standalone, no native leaves | 18,265 | 18,259 | 18,262 | 18,265 |
| Standalone, native leaves | 14,125 | 14,123 | 14,125 | 14,125 |
| Package, no native leaves | 276 | 276 | 276 | 276 |
| Package, native leaves | 59 | 59 | 59 | 59 |
| Client with explicit library, no native leaves | 739 | 739 | 739 | 739 |
| Client with explicit library, native leaves | 208 | 208 | 208 | 208 |

The reader chose `frame` for the original 32,382 standalone successes. The first compiler added `scopedPool` for five entries that start with closed pools, including two whose providers must preserve the pool. The next added `sharedPools` for `race`, `launch` and `write`. Their initial store must have valid typed cells, the required available reservations and enough held capacity for both the frame and pending payloads. The returned accounting covers the remaining cells. [Pool conditions](https://github.com/vive-code-lang/vive/blob/aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c/proofs/lean/ViveProofs/Execution/Storage.lean) · [Three clients](../../../core/std/tests/sync/destinations.vive)

## Whole modules, clients and packages

The batch readers at `9276a79d85` return a witness for every concrete local body in exactly the order of `./dev coverage --entries`. The inventory includes private helpers. A generic body is instantiated when selected by a concrete entry. Imported native leaves and method declarations contribute no local body. The witness for each name is exactly the result of the individual reader. If a proof fails, the batch reports the first failing entry's error after all preceding entries succeeded. [Batch contract](../../../proofs/lean/ViveProofs/Specification/Modules.lean) · [Inventory theorem](../../../proofs/lean/ViveProofs/Specification/Inventory.lean)

The input count is admitted over queried. Every admitted input in these two cohorts received a batch certificate, including 149 empty batches in each. An empty batch means the compiler identified no local concrete body. Counts overlap when an input is also compiled with a provider, as a package or with generated imports.

| Source context | Fixed `39d12f0573` | Split `aa8ae0b645` with applications |
| --- | --- | --- |
| Tracked standalone files | 5,403/6,814 inputs<br>32,390 entries (14,125 with native leaves) | 5,424/6,837 inputs<br>32,488 entries (14,111 with native leaves) |
| Default package manifest | 20/30 inputs<br>287 entries (59 with native leaves) | 22/32 inputs<br>290 entries (61 with native leaves) |
| Package with prepared dependencies | 10/10 inputs<br>48 entries (0 with native leaves) | 10/10 inputs<br>48 entries (0 with native leaves) |
| Original explicit library pairs | 227/296 inputs<br>947 entries (208 with native leaves) | 227/296 inputs<br>947 entries (208 with native leaves) |
| Additional documented bindings | 39/47 inputs<br>111 entries (12 with native leaves) | 39/47 inputs<br>111 entries (12 with native leaves) |
| Clients with staged standard modules | 46/46 inputs<br>309 entries (0 with native leaves) | 46/46 inputs<br>309 entries (0 with native leaves) |
| Explicit host layouts | 3/3 inputs<br>17 entries (0 with native leaves) | 3/3 inputs<br>17 entries (0 with native leaves) |

For explicit library clients the new reader replays admission from the captured library files, client source and logical import paths. It then selects each body from that compilation. The supplemental bindings come from recorded `--core-library` commands and metadata. The vendored clients receive tracked Surface modules under the import paths and any documented Core provider. The three host queries assume the supplied size, alignment and destructor. One Rust fixture uses its documented 64-byte, 64-aligned layout. Two `File` examples use symbolic eight-byte, eight-aligned layouts. [Snapshot reader](../../../proofs/lean/ViveProofs/Supplied.lean) · [Selectors and fixtures](../../../proofs/lean/tools/census_inputs.py)

The split cohort contains 6,452 compiler-tree, 25,455 FFmpeg and 581 DefraDB standalone entries. Three compiler-tree roots depend on the installed projects. The ordinary benchmark resolver materializes FFmpeg `08850df572c7c2339299295cc10fba5395b85401` and DefraDB `2003d646972e561ca0f04167f3d849affe341455` under `ports/`. [Pinned projects](https://github.com/vive-code-lang/vive/blob/aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c/benchmarks/inputs.py)

## Individual compiler claims

Each count gives positive verdicts over roots for which the compiler reports that claim on the original fixed inputs. A second number after `+` counts results conditional on an explicit provider obligation. A dash means no query carried the claim. With the updated reader, every earlier positive verdict retained a positive status. The reviewed compiler `eb11e848a6` and published `9276a79d85` agree on all admission outcomes, eligible entries, verdicts and reported premises across the original 7,150 input contexts.

| Claim | Standalone `aa8ae0b645` | Standalone `9276a79d85` | Packages `9276a79d85` | Original clients `9276a79d85` |
| --- | ---: | ---: | ---: | ---: |
| Reachable concrete instances, `instanceClosure` | 32,390/32,390 | 32,390/32,390 | 335/335 | 947/947 |
| Outcomes of retained framed bodies, `sourceFramed` | 13,621/24,483 | 24,217/24,483 | 236/276 | 237/237 |
| Resolved lexical outcomes, `sourceLexical` | 331/1,711 | 509/1,711 | 25/53 | 86/938 |
| Literal table data and lookup, `sourceTables` | — | 5,075/5,075 | — | — |
| Recorded range and table sites, `sourceTraversal` | 4,132/4,132 | 4,137/4,137 | 81/81 | 56/56 |
| Matching finite schedules, `sourceInterleaving` | 295/295 | 295/295 | 4/8 | — |
| Matching actions at the same ticks, `sourceSchedule` | 289/295 | 289/295 | 4/8 | — |
| Grant safety in the scheduler, `protocolExecution` | 203/203 | 203/203 | 8/8 | — |
| Progress under the protocol assumptions, `protocolProgress` | — | 189/203 | 8/8 | — |
| Service grants retired on ordinary return, `protocolRetirement` | 19/19 | 19/19 | — | — |
| Worker execution, `parallelExecution` | (117 + 19)/136 | (117 + 19)/136 | (1 + 7)/8 | — |
| Return from worker execution, `scheduledReturn` | 87/136 | 87/136 | 1/8 | — |
| Live authority for changed bytes, `byteAuthority` | (18,265 + 14,125)/32,390 | (18,265 + 14,125)/32,390 | (276 + 59)/335 | (739 + 208)/947 |
| Input checks in selected and lowered graphs, `valuePreflight` | 837/837 | 837/837 | 2/26 | 242/242 |
| Corresponding outcomes after optimization, `optimizedGraph` | (24,848 + 2,995)/32,390 | (27,206 + 4,201)/32,390 | (279 + 36)/335 | (689 + 206)/947 |
| Execution of the emitted scalar C worker, `renderedWorker` | 3,613/32,390 | 6,010/32,390 | 33/335 | 185/947 |
| Execution of the emitted public integer function, `renderedExport` | — | 781/6,708 | 2/38 | 0/25 |

On the 136 standalone entries with worker splits, the worker execution claim grew from **63** to **66** to **136** from the baseline through `aa8ae0b645`. The return claim grew from **85** to **87**. The execution claim covers finite prefixes, including waits. A provider must make each attempted call suspend or return a contracted outcome. Termination needs its own proof.

The first `optimizedGraph` reader covered 20,616 standalone, 98 package and 23 client entries. This claim compares completed serial Reference runs of the selected graph and the graph prepared for native lowering with the same policy and provider relation. It erases fault text and includes cases with identical instructions. The `renderedWorker` claim parses the actual C text and proves agreement of finite runs within the scalar C model. It assumes initialized inputs, valid distinct writable objects and the stated integer and compiler-builtin semantics. Interpreting and compiling the C on a real host, the ABI and machine execution remain trusted. [Native claim definitions](https://github.com/vive-code-lang/vive/blob/aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c/core/Vive/Compiler/Coverage/Native.lean)

## Which inputs contributed entries?

Each reader used the source and standard library from the same Git revision. We paired every concrete local body, including private helpers, by context, path, optional provider and procedure. A procedure can occur in multiple contexts. All 7,150 input contexts had the same admission status and root names across the three readers.

- **Standalone** covered 6,814 tracked `.vive` files. The ordinary loader admitted 5,403, including 142 without a local concrete body. The other 1,411 include rejection fixtures and files requiring a library, package or generated imports. Typing succeeded for 5,366 admitted inputs and reported 37 without bodies. The 5,261 inputs with concrete bodies yielded 32,390 roots. The independent CLI inventory matched all 500,256 baseline claim statuses and first unsupported reasons.
- **Packages** covered every tracked `vive.toml`. Of the 30 manifests, 20 loaded directly, and 16 of these contributed 287 entries. The other ten needed the private numeric sources and packed dependencies generated by their tests. They contributed 48 entries. All subsequent readers reused these bytes. `Specification.certifyPackage` received the linked images and retained sources from the package loader. [Fixture recipes](../../../proofs/lean/tools/census_inputs.py)
- **Clients** used all 296 source/provider pairs from the original test metadata. The `--core-library` loader admitted 227, including two without entries. The query at `aa8ae0b645` used `Surface.select` and `Specification.check` on this admitted graph and catalog. The archive identifies the 69 unavailable pairs and their diagnostics. [Original cohort](../2026-12-02-formal/README.md#coverage)

The independent grammar reader found a derivation of `program` for 392/392 value modules, 20/22 mixed modules and 2,243/3,398 logical files containing only retained Surface bodies. Another 413 logical files combined retained and physical Core bodies, and each lacked a Surface grammar derivation. The remaining 1,178 logical inputs comprised 1,132 with only physical Core bodies and 46 with no bodies. All 227 admitted explicit clients had a derivation. Grammar recognition, typed admission and execution each have their own verdict. [Grammar probe](../../../proofs/lean/tools/CensusGrammar.lean)

The corpus at `aa8ae0b645` itself contains 3,103 tracked files following the application split. Of these, 1,713 admit and 1,601 have local runtime bodies. The reader certifies all 6,449 standalone roots, 338 package roots and 947 original client roots in this tree. This run uses the newer sources and package producer.

The `9276a79d85` checkout itself yields **6,506/6,507** standalone entries, **340/340** package entries and **947/947** original explicit library entries. The new unsupported `edit_entry` calls `map_edit`, whose lexical `edit.call hm_edit cells pos state args` needs projection through the generated worker before the source-program query can certify it. The archive retains the exact error and path. [Source fixture](https://github.com/vive-code-lang/vive/blob/9276a79d856e7a5198efba3fe9c7e44da344cb9c/core/tests/integration/objects/storage.vive)

With the sparse edit projection repair applied to that compiler, the same source inventory gives **6,507/6,507** standalone certificates. Only the verdicts for `edit_entry` changed. Its `sourceProgram` and `sourceSafety` claims are proved, and `sourceFramed` becomes applicable with an unsupported result in that revision. To replay the isolated repair, apply the linked commit to the third compiler and repeat its own census. [Projection repair](https://github.com/vive-code-lang/vive/commit/035123a7810f88ab2e1281b5ef8c464bf0dd50b6)

## Reproduce

Use a clone containing the compiler revisions, Lean 4.19.0, Python 3.12 and the host C compiler. The comparison used x86-64 Linux. Each invocation builds its reader from the compiler checkout and the runner from the tool checkout. The repeated runs share the same Git tree, selectors and generated package fixtures. Repacking the five archives in another directory with the baseline compiler produced different archive bytes. The repeat command carries the exact prepared inputs from the first run into each comparison. [Runner and archive guide](../../../proofs/lean/tools/README.md)

```sh
study=$(mktemp -d)
git worktree add --detach "$study/tool"  930d373821c24754a426d03a8cf1085cee2dd36a
git worktree add --detach "$study/base"  39d12f05736fb8f0f72e9c3e14979df4ac197fbe
git worktree add --detach "$study/first" 8223665924ec3cc3358ed0754dfc2246495118a3
git worktree add --detach "$study/after" aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c
tool="$study/tool/proofs/lean/tools/census.py"
python3 "$tool" run "$study/base.tar.xz" --compiler "$study/base"
for target in first after; do
  python3 "$tool" run "$study/$target.tar.xz" --compiler "$study/$target" --repeat "$study/base.tar.xz"
done
python3 "$tool" compare "$study/base.tar.xz" "$study/after.tar.xz" > "$study/change.json"
python3 "$tool" run "$study/current-tree.tar.xz" --compiler "$study/after"
tar -xOf "$study/after.tar.xz" summary.json
```

The initial fixture producer used the runner at `781cc843ee`. Replaying these inputs with `930d373821` yielded identical rows for all 7,150 contexts, with the addition of the grammar verdict. The measured `aa8ae0b645` included this runner and used its own checkout for the probe. The complete unfiltered census and comparison commands exited successfully. [Runner revision](https://github.com/vive-code-lang/vive/commit/930d373821c24754a426d03a8cf1085cee2dd36a)


For the module and supplied-client comparisons, continue in the same shell with the expanded selector. The first repeated run uses the original 7,150 query contexts. The complete run adds bindings, vendored clients and host grants. The application run uses the source revision and pinned external projects captured by its first invocation. [Expanded runner](https://github.com/vive-code-lang/vive/commit/d6850246b30a569ec465cfb2888f72941d35c435)

```sh
git worktree add --detach "$study/expanded" d6850246b30a569ec465cfb2888f72941d35c435
git worktree add --detach "$study/third" 9276a79d856e7a5198efba3fe9c7e44da344cb9c
tool="$study/expanded/proofs/lean/tools/census.py"
python3 "$tool" run "$study/complete.tar.xz" --compiler "$study/base"
python3 "$tool" run "$study/apps.tar.xz" --compiler "$study/after" --application ffmpeg --application defradb
for cohort in base complete apps; do
  python3 "$tool" run "$study/third-$cohort.tar.xz" --compiler "$study/third" --repeat "$study/$cohort.tar.xz"
done
python3 "$tool" compare "$study/after.tar.xz" "$study/third-base.tar.xz" > "$study/third-change.json"
python3 "$tool" run "$study/third-own.tar.xz" --compiler "$study/third"
```
