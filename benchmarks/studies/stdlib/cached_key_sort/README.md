# Owning cached-key suffix sorts

The six registered studies reproduce the original initialized-suffix clocks. The timed region opens immediately before the public owning `Words.cached_child` call and closes when it returns. Construction, pushing all input words, extracting the complete output and checking its stable order run in the same child outside that region. The Rust control calls `sort_by_cached_key`. The Clang++ control stores each projected key beside its original position, sorts those pairs, then applies the permutation.

| Command suffix after `stdlib-cached-key-` | Historical pair | Cells |
|---|---|---:|
| `adaptive` | Monotone-aware word keys against word radix and public generic keys | 28 |
| `public-radix` | Word radix against public generic keys on the same issuer | 14 |
| `clang` | Original indirect cached keys against the Clang++ client | 14 |
| `rust` | Original indirect cached keys against Rust | 14 |
| `dense` | Dense projected keys against the original indirect permutation | 14 |
| `radix` | Word radix against the earlier indirect provider | 14 |

Run `./benchmarks/bench study stdlib-cached-key-adaptive` for the 4,096-word shuffled suffix at both original link placements. Add `-- --profile original` to measure 65,536 sorted, reverse, 97-key, shuffled and rising/falling inputs, a descending shuffled interior suffix starting at 32,768, and the 4,096-word shuffle. Each layout either links the clock first or places a 521-byte NOP pad before it. Both controls and every checked role compare the complete output. The owning clients also check refused cuts at length plus one and at the maximum word, then drain all four retained residents.

The original schedule measures eight balanced pairs per cell, beginning with 64 calls per pilot child. The faster whole-child CPU observation sets a common call count targeting 175 ms. Each child must receive at least 98% CPU service and its physical sibling must record zero busy ticks. The receiver repeats failed pairs in the original shuffled order. The separately labeled shipping comparison rotates the two real shipping issuers and the applicable source treatments with both native controls. It targets 25 ms of whole-child service per role.

Use `-- --cohorts current-library` to measure the ordinary owning API and stdlib that each shipping issuer actually shipped, with Rust and Clang++ as controls. This cohort is separate from compiling an earlier algorithm with a shipping compiler.

The six original tables contain 98 cells and 784 admitted pairs. The surviving five child tapes regrade all 84 of their cells from 2,106 processes, including pilots and refused attempts. The same-issuer radix/generic table retains its 14 paired rows and a cohort report for 346 processes and 112 admitted pairs. Its per-child timing tape was absent from the source archive. [Original observations](original.json.gz)

All five original owning providers have nine retained generated C units. The public carrier `0ed9ef172` has the same complete Core tree as the recorded indirect source `6f3b6d8b`. The dense source `1746d6ff` applies its one recorded stdlib change to that tree. Public `df0556fd`, `4de33870` and `014ce9f9` provide the radix, generic and monotone-aware sources. The historical and shipping issuers are pinned in the builder. The after source removes the retired `import storage` dialect marker. [Provider outputs](original-providers.json.gz) · [Source and build recipes](products.py) · [Dense source change](dense-source.patch)

## Xeon qualification

The six bounded selectors took 1.12–2.17 seconds with prepared products. Full reissue admitted 784 of 787 original-source pairs. The two supplemental shipping runs each admitted 672 groups, with 679 and 674 attempts. Each pair of shipping blocks runs the complete arm order in opposite directions. Every admitted child had at least 98% CPU service and zero physical sibling busy ticks. All bounded and full cohorts together recorded 10,808 child processes, including pilots and rejected groups. [Process observations](results/observations.json.gz)

At both shipping revisions, the ordinary owning word-key API produced the same cached-child object and complete executables as the corresponding adaptive-source build. The object is 6,712 bytes before and 6,648 bytes after. Each of the four full executables is 4,584,880 bytes. The ranges below cover both linked placements and both balanced runs. A ratio below one means the after program took less time. [Complete source, issuer and layout comparisons](results/xeon-8573c.json)

| Original shape | Post/pre | Post/Clang++ | Post/Rust |
|---|---:|---:|---:|
| sorted-65k | 0.988–1.005× | 0.316–0.326× | 0.733–0.743× |
| reverse-65k | 0.999–1.005× | 0.355–0.358× | 0.697–0.705× |
| 97-keys-65k | 0.990–1.005× | 0.200–0.207× | 0.494–0.502× |
| shuffled-65k | 0.995–1.008× | 0.373–0.380× | 0.763–0.770× |
| rising-falling-65k | 0.981–0.989× | 0.177–0.188× | 0.555–0.561× |
| interior-shuffle-desc | 0.993–1.020× | 0.360–0.369× | 0.704–0.726× |
| shuffled-4k | 0.986–1.020× | 0.361–0.376× | 0.728–0.761× |

The earlier indirect program took 2.859–3.245× the Rust time and 1.405–1.575× the Clang++ time on the 65,536- and 4,096-word shuffles. The dense replacement took 8.971–9.022× the indirect time on rising/falling inputs and 2.502–2.512× on 97-key inputs. The current word-key program beat both controls on all seven shapes in both placements and both runs. Across all five restored algorithms, no individual shape and placement showed a repeated shipping-compiler slowdown above 5%. [Cached slice ordering investigation](https://github.com/vive-code-lang/vive/issues/147)
