# Prepared ordered retain

These studies construct an ordered map or set, change its contents in a marked `map_work` or `set_work` call, and then check every removed and retained key. Maps also check the corresponding values. The mark excludes construction, final digest computation and destruction.

```sh
./benchmarks/bench study stdlib-ordered-retain-keep-profile
./benchmarks/bench study stdlib-ordered-retain-source-grids -- --grid prefix --case map-sparse-removal
./benchmarks/bench study stdlib-ordered-retain-worker-interventions -- --worker base --worker vv_p_25 --worker omit-vv_p_25
```

The keep profile exercises the original and resident set walks, Clang++ and Rust, and the resident source under both Vive unification issuers. `--full` selects 16, 4,096 and 65,536 keys and reports the large set’s per-instruction reads, writes and execution counts. Callgrind models cache and branch behavior. The branch-miss counts belong to that model. Add `--clock --count 65536 --blocks 12 --cpu CPU --sibling SIBLING` for the native prepared clock. It pairs each comparison arm with post-unification Vive, checks the entire digest, and records process CPU and sibling activity.

The seven grids cross empty, short, all kept, all removed, half kept, sparse removal and alternating insertion with maps and sets. `--full` runs each source with its historical compiler, both unification issuers and both language controls. The two storage grids have the same Vive source. Their historical issuers differ. Use `--grid`, `--case` and `--arm` to select a single boundary.

`vv_p_25` is the checked specialization of `btree_set_retain_next`, which forwards its inner state to `btree_retain_read_next`. [WorkerNames.lean](WorkerNames.lean) resolves generated indices back to original source declarations through the historical checked and lowered graphs.

The worker study compiles the two original storage treatments and applies their changed generated functions individually, together and with each one omitted. The historical 65,536-element experiment has nine apply controls and seven omission controls. The default exercises the base, full change and the largest individual change on 4,096 keys. Add `--directions` to compare direct input, direct output, both fields and the two staged fields. `--full --directions --check-only` checks all 14 original histories for each of these four variants.

All three studies support `--check-only`, `--artifacts DIR`, `--report FILE`, and `--jobs N`. They require x86-64-v3 Linux, Valgrind, Clang/Clang++ 18 and Rust 1.88.0. `--before-core` and `--core` accept existing Vive compiler builds. `--issuer REVISION=CORE` selects a historical build. Cold setup reconstructs the recorded Git sources and builds the matching Lean 4.19 issuers. Use `--prepare-only` to build the selected clients before collecting counters.

## Source selections

The source packet retains eight original Git trees. It shares unchanged files and the older compiler patch with the stable/retain campaign. The later storage compiler is reconstructed against public Core `258d5e630`. Both shipping issuers compile the same library source for each grid.

| Selection | Library | Original nativeC |
|---|---|---|
| original | `beb70959528d` | `1edbd3ab4e21` |
| resident | `20d3d2daa5c1` | `1edbd3ab4e21` |
| storage-before | `3a694bb343e7` | `a8b76574db9a` |
| storage-after | `3a694bb343e7` | `3a694bb343e7` |
| advance | `d503522933f1` | `a8b76574db9a` |
| both | `064b58e42675` | `a8b76574db9a` |
| resident-walk | `15c88f7068a1` | `a8b76574db9a` |
| prefix | `f9b5a64f7ad2` | `a8b76574db9a` |
| deferred | `2390f8431e3d` | `a8b76574db9a` |

[Original and fresh measurements](../../../results/2026-11-02-history/evidence/stdlib/ordered-retain-interventions.md)

The measured cursor and visit-state work in prepared ordered-set retain is tracked in [issue #250](https://github.com/vive-code-lang/vive/issues/250).
