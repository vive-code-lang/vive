# Shared Surface signatures, call frames and byte writers

The 682 production modules use **732,812 eligible tokens** at `e5f851343`, compared with 846,883 in Core. This gives 1.156× for the full corpus. The [counter](../../../surface/design/token-syntax/count.py) excludes comments and the literal bodies of the same 27 fixed tables from both arms. Protocol strings and their library helpers are included.

| Module group | Files | Core | Surface |
| --- | ---: | ---: | ---: |
| Stdlib | 136 | 194,810 | 163,703 |
| DefraDB | 139 | 125,247 | 111,606 |
| FFmpeg | 407 | 526,826 | 457,503 |

The frontend expanded 449 repeated operation sequences in 204 files, 1,686 same-named call argument ranges in 283 files, and module-local signature types in 316 files. At each step, both forms produced identical procedure headers, local declarations and instruction operands for every affected file. Locations were excluded from this comparison. Four protocol text tables produced identical generated C across their ten exported procedure consumers. All 682 roots passed admission, including both transfer experiments with their providers.

## Native runtime

The 36 generated worker translation units for the 117 existing benchmark cases match the [previously timed revision](../2026-11-16-logical-surface/README.md) byte for byte. Separate paired native timings cover changed FFmpeg and DefraDB writers and image probes. Both arms used the same Clang on each host. Each writer measurement contains 24 interleaved pairs of processes and 262,144 invocations per process. Ratios are median migrated time divided by baseline time. The mixed input includes short destinations.

| Worker | M5 complete | M5 mixed | Xeon complete | Xeon mixed |
| --- | ---: | ---: | ---: | ---: |
| HTTP response header | 0.540 | 0.550 | 0.586 | 0.602 |
| Y4M stream header | 0.776 | 0.796 | 0.991 | 0.998 |
| Y4M color range | 0.705 | 0.782 | 0.906 | 0.933 |
| Y4M frame marker | 1.003 | 0.992 | 1.006 | 1.000 |
| Signed decimal | 1.038 | 1.018 | 1.004 | 0.995 |

The two signed-decimal workers also compile to byte-identical M5 assembly when compiled separately. Paired writer checks matched emitted bytes, canaries, success or refusal and the public result across 49,420 calls. The HTTP comparison covers a short buffer after a partial status write and a nonempty 204 response. All 25 image probes matched on 52,200 inputs and logical lengths. The two DPX runtime ratios were 1.031 and 0.955 on M5, and 0.916 and 1.013 on Xeon. SVG gave 0.971 and 0.992 on M5, and 0.996 and 1.009 on Xeon. GEM and XWD retained their earlier implementations after alternative lowerings regressed on Xeon.

## Compiler and rebuild time

Twelve interleaved M5 trials measured Core and Surface in fresh compiler processes. B-tree checking took 46.0 and 54.1 ms respectively. QOI C export took 31.7 and 33.3 ms. Uvarint C export took 26.7 and 27.2 ms. These measurements include process startup.

Ten paired M5 builds timed a package exporting the production uvarint decoder and DocID validator. Cold builds took 337.5 ms in Core and 351.3 ms in Surface. No-op builds took 187.3 and 194.5 ms. After editing the decoder's bias, rebuilds took 308.8 and 310.6 ms. Each edited build rechecked only the decoder, and the native caller observed the new value. These results describe this two-export package.

Restore the generated workers, timing drivers, raw paired samples and per-file counts with `python3 scripts/artifacts.py restore logical-surface-protocols-20261116 --from release`. In the restored `writers/` and `probes/` directories, `python3 run.py` rebuilds and times both arms with Clang.

## Single-use scalar values

At `6633e0af2`, 287 files express selected single-use scalar definitions directly at their use. The full eligible corpus is **730,517 tokens**, including 163,421 in stdlib, 111,375 in DefraDB and 455,721 in FFmpeg. The sixteen design examples cost 4,409 tokens against 7,962 in Core. All 682 production roots admitted.

The first candidate changed generated C for nine of the suite's 36 workers. Twelve paired blocks on M5 and Xeon timed the 22 affected workloads and checked all four comparison arms. Only portable SHA-256 and the portable SHA-1 DocID worker had different machine text. The parent-block workload took 1.342× on M5 and 1.217× on Xeon. DocID took 1.346× and 1.039× respectively. Those four SHA source files retained their earlier expressions. Fresh exports of the two affected procedures and their two instruction-backed variants matched the prior qualified C byte for byte. Both hosts produced identical worker machine text for the remaining seven changed C exports. The writer and probe observations matched again. Native runtime coverage remains bounded to these workloads.

Restore `logical-surface-values-20261116` with the artifact tool for the paired samples and the trial C, including the rejected SHA changes.

## Borrowed places

Production at `8257f79bc` uses **728,146 eligible tokens**. A local binding can infer the reference type of `&key`, and a borrowed result can return `&visit.key` with the collection origin in its signature. The migration replaced 237 explicit field borrows and 116 local borrows across 53 files. Where a temporary loan had a single scalar read, the source now reads the record field directly.

All 682 production roots passed admission. The borrowed hash controls passed 1,722 collection histories, 35 reference checks and two rejected loans. The B-tree controls passed 1,168 stock Rust replacement histories, 30 reference checks, 3,932 allocation histories, 216 retries and three rejected programs. The separate resource map control passed 32 histories, seven reference checks and 256 allocation histories.

Seven of the 36 benchmark exports changed C. Twelve paired blocks covered the 30 workloads that use those workers. All produced identical worker machine text for both arms on M5 and Xeon. Median ratios across those workloads were 0.991 and 1.001 respectively. The checks on the other 29 exports compared the generated C directly. Restore the raw samples and workers with `python3 scripts/artifacts.py restore logical-surface-borrows-20261116 --from release`.

## B-tree iterator storage

At `073e79b2a`, a full B-tree iterator stores its range alongside the remaining count. Advancing and cloning use the stored range field directly. Each nested position retains the exact shared view supplied by the caller, even if the containing record also owns ordinary state. The checker rejects packing and unpacking a sibling position through another view of the same type.

The final eligible corpus uses **727,960 tokens**. The stdlib contributes 161,071, DefraDB 111,184 and FFmpeg 455,705. All 682 roots passed admission. All 36 workload exports produced identical C to the preceding borrowed-place revision. A separate iterator driver exercised the change on M5 and Xeon with 8, 64 and 127 keys, forward and mixed traversal, and cloned map and set iterators. Across 25 interleaved process pairs per case, the twelve median runtime ratios ranged from 0.365 to 0.879 on M5 and 0.719 to 0.986 on Xeon.

The Rust comparison checked 5,466 ordinary map/set histories and 645 forced allocation histories. A second comparison checked the same counts for key/value projections. Each comparison also replayed 165 complete iterator frames in the reference executor. An earlier implementation that unpacked the range for each step slowed Xeon map traversal. The retained trial timings and final paired samples are available via `python3 scripts/artifacts.py restore logical-surface-iterators-20261116 --from release`.


## Logical signatures throughout production

At `c56196cbe`, the 682-file corpus uses 708,517 eligible tokens against 846,883 Core tokens. The remaining 154 physical headers were migrated, including 82 scalar bodies, the named map and sequence frames, and initially vacant caller scratch space. A taken value can return on either exit. Multiple results bind in their declared order even when they occupy earlier formal positions. The integration caller checks reversal of two taken words and observes both outputs of a refused call.

Among 36 suite exports, nine C units changed from `073e79b2a`. All nine produced identical worker machine text on M5 and Xeon. The 33 affected workload shapes ran in 12 paired blocks per host with independent correctness checks on all four arms. Median Surface/prior time across shapes was 0.9994 on M5 and 0.9987 on Xeon.

A Core caller read the success flag and scalar result of each of the 82 scalar procedures, including private workers and edited input words. Both source versions agreed for 1,024 inputs per procedure per host (83,968 observations on each). All 82 caller assemblies matched on M5. On Xeon 81 matched. The remaining Matroska end-tick caller took 1.001× baseline across 16 paired blocks. The original QOI extent lift took 1.204× on M5. Explicit extent guards bound both factors, and the final QOI and Y4M workers recovered the baseline assembly on both CPUs.

Four transpose workers express their packed row loop using five compile-time layout rows. The complete native assembly matched each baseline on both hosts. Each version of each worker passed 18,816 pixel comparisons and 15 refusal cases. Runtime samples exercise five packed and three wide pixel sizes, including a narrow partial tile and a larger rectangle. These are direct worker observations.

On M5, paired Core/Surface median check times were 43.65/52.36 ms for B-tree. QOI export took 31.63/35.26 ms and uvarint export took 24.45/25.03 ms. Across ten paired package builds, cold build took 314.40/321.55 ms, no-op build 184.53/173.63 ms and a one-helper edit 294.72/304.76 ms. The edited decoder returned the new value through the rebuilt native product.

Restore the two-arm workers, paired samples, correctness counts and build measurements with `python3 scripts/artifacts.py restore logical-surface-frames-20261117 --from release`.


## Packed field sequences

At `7230f2f19`, 61 production modules read or write 447 fields in 125 ordered sequences. A byte offset advances by each layout's width. All 61 modules expanded to exactly the preceding Core headers and operation operands. All 36 benchmark worker C exports were byte-identical. A native caller exercised short inputs between fields and replacement of the original offset by the first read. A separate writer exercised 44 combinations of start offset and extent, comparing the complete destination including canaries. All 682 production roots passed admission. The eligible source now measures 706,019 tokens, leaving 282,578 to remove for 2×.


## Structured loops

At `a38268270`, 452 procedures across 239 modules use structured loops in place of manually named backedges. For each retained procedure the checked instruction sequence, slot occupancy and unwind order matched the previous version. Three candidates retained their original control flow, including the PNG row worker and the channel scan. All 682 production roots passed admission. The 36 suite worker exports remained byte-identical. The resulting source costs 701,824 tokens, or 1.207× versus Core. The outstanding 2× gap is 278,383 tokens.


## Conditional calls and tuple publication

At `3396ae216`, 15 loops and nine branches use an operation's actual success or refusal as their condition. These include draining a hash map, locating a vacant bucket and testing membership in a B-tree. The checked instructions, slot occupancy and unwind order matched for all 24 procedures. A Core caller verifies both live outputs on refusal through an ordinary tuple call and through a structured condition.

Another 255 procedures in 150 modules now return already-computed values together. Surface can publish a disjoint word or literal directly. A cyclic assignment still snapshots its operands before the first write. All 255 converted procedures produced identical checked instructions and unwind states to their previous assignment sequence when compiled with the new frontend. Of the 36 suite C exports, 35 stayed identical across the frontend and source changes. The AV1 header worker had identical machine text on M5 and Xeon, and its four benchmark arms passed. The corpus contains 699,235 eligible tokens against 846,883 in Core. The 2× gap is 275,794 tokens.

## Ordered guards, owned ranges and protocol patterns

Revision [b3d4a2656](https://github.com/vive-code-lang/vive/tree/b3d4a26568c096244e181545a29e2fc3078c832e) uses **690,135 eligible Surface tokens**, down from 699,235. The Core baseline remains 846,883. All 682 roots admitted, including the two recode roots with their generated providers. Re-exporting all 36 suite workers for 117 cases produced the same C as the preceding qualified workers. These workers were compared byte for byte. This round timed the changed HTTP path separately.

The frontend emits predicates in source order when a guard shares one exit. Across 357 modules, 2,280 previously separate predicates now form 961 groups. Another 195 modules use direct min/max expressions, compound updates or ordered drops. Multi-column static rows and typed field lists describe repeated operations in 85 modules. For each retained source edit in these cohorts we compared the checked instructions, live places and unwind order. Five B-tree set range/iterator procedures open the owning record with `with edit` and restore it on their exits. Their checked instructions, occupancy and unwind order matched. Native B-tree set results matched Rust on 5,760 histories. A further 2,144 traces covered resource effects, refusal and retry. The reference executor checked 51 histories.

The private DefraDB HTTP method parser now matches four byte literals. Native checks included 180 method boundary and single-bit mutation cases plus 4,563 truncated and complete request observations across the normal, stock and dynamic entry points on each host. The table shows median candidate/control **runtime** ratios for 27 alternating paired blocks at the private worker used by the request parsers. The harness passes checked views directly.

| Distribution | M5 Max | Xeon Platinum 8573C |
| --- | ---: | ---: |
| Recognized methods | 0.693 | 0.823 |
| Same-length wrong final byte | 0.669 | 0.891 |
| Too short for any method | 1.000 | 1.000 |
| Mixed recognized and unrecognized | 0.728 | 0.918 |

The three public request parsers also ran 24 paired blocks on complete, rejected and mixed traffic. Their nine median ratios ranged from 0.920 to 1.025 on M5 and 0.891 to 0.991 on Xeon. The 1.025 M5 stock-parser result had a paired bootstrap interval of 0.96–1.06. A synthetic public method export was sensitive to link order on Xeon. Its independently linked short-input call took 1.049× the control. Production exposes the full request entry points and calls the private method worker internally.

Two candidate migrations exceeded the runtime budget. Replacing the shared byte-prefix loop with exact view equality slowed the Xeon SVG probe to 1.643× on complete inputs and 1.338× on mixed inputs. Rewriting the Matroska decoder as one tag match reached 1.114× on wrong-track inputs on M5 and 1.059× on Xeon. Both production sources retain their qualified implementations.

The M5 two-export package had median **build times** of 392.95 ms in Core and 380.47 ms in Surface. No-op builds took 201.00 and 211.19 ms. After an observable decoder edit, **rebuild times** were 338.77 and 339.79 ms. Each figure covers ten paired samples. Restore the paired samples, generated units, harnesses and comparison receipts with `python3 scripts/artifacts.py restore logical-surface-patterns-20261117 --from release`.

## Shared transpose kernels

At [2f14f5f89](https://github.com/vive-code-lang/vive/tree/2f14f5f891b27f30aa1f62404a0c13237a8915af), the production transpose and compact comparison worker import their common row copies, lane swaps, tile origins and square transposes. Each retains its pixel wire layout and tile schedule. Both exports keep byte-identical C. On M5 and Xeon the generated assembly matched, and each worker and control passed 18,816 pixel comparisons and 15 atomic refusals. Sixteen native shapes per worker covered eight widths, narrow partial tiles and larger rectangles. The historical tile comparison also prepares all three residual variants from the source revision that produced their patches.

The full corpus now costs **689,023 tokens**, including 1,272 from the new helper module counted once. Sharing saved 1,112 tokens. A further experiment extracted rectangle validation and returned eight scalar results. It passed the same correctness controls but slowed the 3×17 one-byte production case to 1.089× on M5, with a worst measured production ratio of 1.142× on Xeon. That extraction was held. The retained and rejected candidates are available with `python3 scripts/artifacts.py restore logical-surface-tiles-20261117 --from release`.

## Checked and wrapping word arithmetic

At [05c877343](https://github.com/vive-code-lang/vive/tree/05c8773435f4444f39c76ec30e01cbaf4c617c2b), 1,129 logical procedures in 287 modules share explicit lexical word-arithmetic settings. The corpus uses **684,956 eligible tokens**, including 1,261 in the shared transpose module. Selecting wrapping semantics once removed 5,835 individual operator marks. The declarations themselves count toward the total. A checked Core caller exercised overflow and shifts by 63, 64 and 65 across two mode boundaries. Checked instructions, occupancy and unwind order matched for every migrated production root. All 682 roots admitted and all 36 generated C workers for the 117 suite cases matched the preceding revision byte for byte.

Twenty alternating before/after admission samples including process startup took 52.94/52.81 ms for B-tree and 28.97/30.56 ms for the MPEG audio transform on M5. These measure compiler work. The benchmark workers generated byte-identical C. Restore the admission samples, equivalence receipts and oracle summary with `python3 scripts/artifacts.py restore logical-surface-arithmetic-20261117 --from release`.

## Structured branches and private hash-map calls

At [2bfd13ad3](https://github.com/vive-code-lang/vive/tree/2bfd13ad3310c022a57953f8b443e732f100a526), 252 modules use structured success or refusal branches in place of 613 local branch labels. Every retained edit preserved the checked instruction graph, live places and unwind order. The two private word-map helpers take the three and five fields they use. A 32-key workload and a 65,536-key workload matched the independent digest on M5 and Xeon. Twenty-eight paired blocks per workload gave candidate/control runtime ratios of 0.993 and 1.000 on M5, and 1.003 and 1.000 on Xeon. All 682 corpus roots admitted and the 36 suite worker exports remained byte-identical.

The corpus now uses **681,935 eligible tokens**, including 1,261 in shared helper code. The 16-module design sample uses 4,327. The complete corpus needs another 258,494 tokens removed to reach 2×.

The DefraDB UTF-8 validator and quote decoder were tested for consolidation. Both must handle truncated and malformed sequences, while the quote API returns the original first byte with a zero width for malformed input. A common scalar decoder passed 1,245,953 observations per host. Replacing the entire validation loop lost the existing 64-byte ASCII scan and took 6.850× on 128-byte ASCII input on M5 and 3.227× on Xeon. Keeping the ASCII predicate loop recovered that path. Short ASCII validation still took 1.063× on M5, and 8–23 byte ASCII strings took 1.052× on Xeon. The existing validator and quote decoder remain in production. The retained trials and native harnesses are available with `python3 scripts/artifacts.py restore logical-surface-branches-20261117 --from release`.

## Calls with explicit continuations and borrowed set sides

At [ebc83211c](https://github.com/vive-code-lang/vive/tree/ebc83211c8fe062d78281c3aff41c197ac32e40e), 2,333 call sites across 311 production roots omit a redundant `invoke` when the signature and outcome are visible to the frontend. The signatures, actual arguments and effects on both exits are the same. The migrated procedures have identical checked instructions, slot occupancy and unwind order. Two additional B-tree set algebra procedures place the side cursor under one edit scope through clone, peek and advance. All 2,520 sorted, native and Rust tagged algebra histories agreed. The check included 21 reference histories and another 2,008 allocation and retry histories.

The complete corpus now costs **679,559 eligible tokens**. All 682 roots admitted and the 36 generated C workers for 117 suite cases were byte-identical to the previous cohort. The source changes in this cohort use the same checked operations, and no new native timing was taken. Restore the admission, equivalence and correctness receipts with `python3 scripts/artifacts.py restore logical-surface-call-edges-20261117 --from release`.

## Single-result division

At [62f5f18bb](https://github.com/vive-code-lang/vive/tree/62f5f18bbc6097b61b51de87815863a17489725a), 57 production modules express the quotient or remainder they actually consume. The frontend still emits the same checked division at the same program point. The comparison renamed local slots by operand use and omitted only non-argument word slots written by division and never read, addressed or observed by another instruction. Checked operations, branch targets, live mapped slots and ordered owner cleanup matched. All 682 roots admitted. The full corpus costs **678,983 eligible tokens**, including 1,261 in the shared transpose module.

Only the planar scaling worker changed its C out of 36 suite workers. Clang emitted byte-identical assembly for it on M5 and Xeon. Fourteen paired runtime blocks gave candidate/control ratios of 0.996 and 0.997 on M5, and 0.998 and 0.981 on Xeon, for YUV420→RGB0 and BGR24→YUV420 respectively. Both workloads passed the native checks against C++ and Rust on each host. Restore the measurements, comparison source and generated C with `python3 scripts/artifacts.py restore logical-surface-divisions-20261117 --from release`.

## Collection families, local definitions and timestamp arithmetic

At [c49ee7a63](https://github.com/vive-code-lang/vive/tree/c49ee7a635173d04a17215f578526e080685c770), the 682 production roots admit and cost **674,143 eligible Surface tokens** against **846,883 Core tokens**. The reduction is **1.256×**. The 2× target requires another **250,702 tokens**. The 16 design-sample files now use 4,322 tokens in production against 7,962 Core tokens.

Fifty-eight declaration families share 123 procedures in 33 modules. For example, the B-tree key and value iterators share forward and reverse traversal, including the type and origin of the projected loan. The expanded declaration headers and every body operand matched the old definitions in source order. A separate 101-module change removed 257 labels by taking the success edge as fallthrough and preserving the explicit refusal. Both exits, occupied slots and unwind order matched, including the threaded transfer implementation checked against its build-selected provider. Earlier, 58 modules rewrote 88 excluded-value guards as literal sets with identical checked control flow.

In 259 modules, word definitions now supply redundant local declarations. The comparison renumbered local places by operand use and retained argument numbers, slot types, both edges, occupancy and unwind order. Native timing still matters when equivalent slot numbers reach Clang in a different order. The candidate timed 39 workloads in fourteen paired blocks on each target. The B-tree set-keep case took 1.025× on M5, with a 95% interval of 1.004–1.116. Restoring the B-tree locals recovered the earlier C for both B-tree benchmark workers. The separate declaration-family and fallthrough edits are retained. Of the 36 final workers, 25 reproduced their previous C byte for byte. The other 11 reproduced the measured candidate C. PNG and planar scaling were the retained workers with different machine text on M5, and PNG was the only one on Xeon. Their four case medians ranged from 0.966–1.008 on M5 and 0.976–1.005 on Xeon.

FFmpeg timestamp rescaling now imports the stdlib’s unsigned high/low word product. Both source versions passed the FFmpeg 8.1.1 oracle on M5 for 266,160 rescales, 183,060 rational rescales, 144,180 comparisons, 66,697 stable additions, 274,993 delta calls and seven refusal checks. The separate wide-integer oracle checked all 266,160 rescales. Five stateful chains matched their reference endpoints. The paired timing harness also compared both workers with an independent 128-bit integer oracle on 5,120 inputs per target.

| Timestamp input | M5 candidate / prior | Xeon candidate / prior |
| --- | ---: | ---: |
| Positive packet clock | 0.589 | 0.924 |
| Mixed full-width | 0.965 | 0.998 |
| Rounded or overflowing | 0.969 | 1.003 |
| Minimum, maximum and overflow | 0.966 | 0.966 |
| Negative packet clock | 0.784 | 0.766 |

Each ratio is the median of 24 interleaved pairs. The pinned FFmpeg oracle ran on M5. The native rescale timing and integer oracle ran on both targets. M5 process startup, loading and checking were timed separately with the same frontend and 19 paired runs. Previous/current medians in milliseconds were 52.08/51.90 for B-tree, 39.03/38.55 for owned hash map, 29.79/29.32 for timestamps and 28.18/28.27 for JSON spans. Restore raw timings, oracle results, comparison code and the original missing-provider observation with `python3 scripts/artifacts.py restore logical-surface-collections-20261117 --from release`.

## Field cursors, protocol text and CRC

At [361425a2e](https://github.com/vive-code-lang/vive/tree/361425a2ef6aa5be32e82ae593805b5f42bcd656), all 682 production roots admit. The eligible source costs **667,625 Surface tokens** against **846,883 Core tokens**, or **1.269×**. The remaining 2× gap is **244,184 tokens**. The 16 design-sample modules cost 4,419 tokens, or 1.80×. Moving a shared CRC recurrence into one of those files raised the sample total by 97 tokens while removing 90 from the project as a whole.

An editable offset in `read src[edit at] u8(tag) u16be(length)` advances after each successful field. When only the first byte fits, the updated cursor and tag remain observable. A later write sees the cursor at that field. The native caller exercised short and complete inputs, destination canaries and a write referencing its own current offset. Across 136 production files, 329 field sequences now express 125 reads and 220 writes with their cursor updates. The checked control-flow graph, register types, occupancy and unwind order matched after renaming local word places. Draft 227 / contract 239 passed the paired specification check and all 247 positive and rejection fixtures, 23 oracle inputs, 58 native storage programs and four Rust-host inputs.

Twenty-three byte tables contain 2,402 bytes of application text, including REST responses, CBOR field names, GraphQL schema names and error messages. Writing protocol fragments as quoted bytes saved 5,129 tokens. The checker compared every decoded table entry and all procedure operations in each of the 22 changed modules. All these bytes remain in the eligible count.

Hash-map writes and vacant insertion now reopen the map and settle the entry through scoped ownership. The allocation oracle reflects the first insertion into a zero-capacity map. A distinct key-identity fixture explicitly reserves one entry and keeps a live loan across a consume in the rejection client. The retained implementation passed 6,888 resource and refusal histories, 72 original-key histories, 123 reference runs and both rejection clients under ASan and UBSan on M5. A shorter settlement that relied on the implicit failure cleanup changed native layout and took 1.031× on a 128-entry M5 miss workload across two link orders. Spelling out both outcomes inside the same scopes recovered byte-identical C for the cached hit and miss lifecycle workers. The two main-suite hash-map workers reproduce the C timed on nine shapes against the previous Vive, C++ and Rust implementations on M5 and Xeon. Across those nine cases the median candidate/prior ratio was 1.000 on M5 and 0.994 on Xeon. The other 34 suite workers match the previous qualified C.

Ogg, FFV1 slices and Matroska codec-private records now use one unreflected IEEE CRC byte table. The Ogg seal and page-info exports and FFV1 slice CRC reproduced their previous C exactly. The Matroska record checker uses a byte lookup in place of eight polynomial steps per byte. Both implementations matched an independent polynomial oracle on 97,856 short, complete and corrupted observations per host. Across seven record sizes from 5 through 1,024 bytes, paired runtime was 0.085–0.286× the previous time on M5 and 0.140–0.314× on Xeon. These figures measure record validation. Restore the native inputs, cases and receipts with `python3 scripts/artifacts.py restore logical-surface-cursors-20261117 --from release`.

## Scoped resources and padded packet reads

At [9789c2d0e](https://github.com/vive-code-lang/vive/tree/9789c2d0edae185538fdbc4f323ad06bf5c378f8), the corpus uses **667,302 tokens**, or **1.269×** against 846,883 in Core. The 2× target is **243,861 tokens** away. All 682 roots admit, including both build-selected transfer fixtures.

Thirty-one procedures in eleven modules now open resources with scoped ownership. Their success and refusal instructions, occupied slots and ordered unwind actions matched the preceding code. The production examples include a rejected channel send that restores its endpoint, consuming a successful media release, and rebuilding a staged output after a refused codec operation. The Lean frontend now reads mobile declaration modifiers from the same function as Core and substitutes concrete types into locally defined record aliases. The alias probe resolved two reversed generic arguments through a second alias to a pair holding `ref<word>` and `word`. The native caller exercised an aliased mobile record through the ordinary field and return paths.

The E-AC-3 bitstream filter now reuses the existing padded packet reader. Its checked window, short-tail zero extension and next bit position have the same implementation as the other padded readers. Both public audio exports reproduced their previous C byte for byte. All 36 suite worker exports also reproduced their preceding qualified C. Restore the comparison, changed-module list and receipts with `python3 scripts/artifacts.py restore logical-surface-settlement-20261117 --from release`.

## Adjacent value reads and held migrations

At [20fdfd834](https://github.com/vive-code-lang/vive/tree/20fdfd8344d0c85d317b17a77584e988a0aeba21), 203 single-use local scalar definitions in 124 modules were replaced by their expressions at the immediately following use. All 682 roots admit. Checked operands, refusal edges, occupied slots and unwind order matched with local places renumbered by use. Of 36 suite worker exports, 29 matched the preceding C and seven differed. All seven had identical machine text on M5 and Xeon. Fourteen paired blocks across 16 affected workloads gave median candidate/prior ratios of 0.993 on M5 and 1.000 on Xeon across case medians. Both implementations passed the C++ and Rust workload checks on each target. Three other candidate substitutions changed checked operations and were held. The full corpus costs **666,401 eligible tokens**, or **1.271×** against Core. Another **242,960 tokens** must come out to reach 2×.

Two deeper library consolidations were held. Using the stdlib’s signed-division implementation in FFmpeg rational reduction took 1.116× on one full-width Xeon GCD workload. Using the rational port’s implementation for both recovered identical rational C but slowed standalone signed division and SCC timestamp rendering. Both copies agreed with an independent 128-bit oracle on 8,192 signed divisions and on all bytes and outputs for 458,752 SCC calls per host. A native signed-division prototype improved rational reduction but still regressed other inputs. Five native exports were regenerated after restoring the originals and matched their control C exactly.

Rendering DefraDB collection metadata directly from the 13 protocol strings improved full collection rendering, but changed the public fragment writer’s short-buffer cost. Direct writes took 1.357× on M5 and 1.276× on Xeon for that workload. A bounded bulk-copy version improved complete large fragments, but the three-byte fragment still took 1.148× on M5. The four trials agreed on 16,000 fragment cases and 6,150 whole-collection cases per host, including partial outputs, canaries and scratch state. The original dispatch and offset table are retained, with quoted source for the fragment bytes. Both final metadata exports matched the control C exactly. Restore the runtime receipts, oracle harnesses and held metadata sources with `python3 scripts/artifacts.py restore logical-surface-adjacent-values-20261117 --from release`.

## Logical C providers and record fields

At [92de4397b](https://github.com/vive-code-lang/vive/tree/92de4397bb05257a9a5ab6f608aae60e59e13238), all 568 production C provider declarations use logical signatures. In 68 modules we compared the exact ordered ABI places, resolved live sets on both exits, provider symbols, transfer modes and expanded call instructions. Another 76 modules now infer fresh destructured fields from their records. Their checked instructions, types of used places, occupancy and unwind order matched after local renumbering. Nine image probes share two compile-time declaration families. All 25 exports from that image module regenerated byte-identical C.

All 682 production roots passed admission. Of 36 suite exports, 34 regenerated byte-identical C. The two remaining workers, owned hash set and B-tree retain, yielded identical machine text with Clang on both hosts. Thirteen workloads ran 14 paired blocks each. Median of the per-workload time ratios was 1.000 on M5 Max and 0.993 on Xeon Platinum 8573C. Both runs passed all four implementation checks. The M5 B-tree map and set each passed 957 Rust-oracle histories and 51 reference histories. Hash-map entry passed 6,888 resource histories, 72 original-key histories, 123 reference cases and two rejection cases. The native provider/client exercised partial record writes, separate success and failure outputs and a shared output on both machines. Export without the declaring-module grant was refused.

Source size is 656,053 eligible Surface tokens against 846,883 Core tokens, including the shared module and the same 27 payload exclusions. This is 1.291×, with 232,612 tokens remaining to reach 2×. Restore the counts, ABI comparison, workload receipts and oracles with `python3 scripts/artifacts.py restore logical-surface-provider-fields-20261117 --from release`.

## Nested B-tree ownership

At [2baab2836](https://github.com/vive-code-lang/vive/tree/2baab28368e590924f3af1a26bba5098cb8259ab), four B-tree retain operations scope the visit, cursor and tree. On success the caller receives the scan. On refusal the caller receives the original visit and any promised value. Nested scopes reassemble the same handles in reverse opening order. The map and set each matched 957 Rust-oracle histories. The owning versions each matched 504 histories. Injecting allocation refusal covered 559 map cases and 328 set cases. The test observed all 23,868 original map payload releases and 11,934 set releases. Release and ASan/UBSan builds agreed. Six other production modules use an immediately consumed scalar expression identified through the checked SSA. Their checked instructions and cleanup matched after renaming locals. Other scalar rewrites whose graphs differed were held.

All 682 roots admitted. Five suite workers changed C, including SHA, DocID and B-tree retain. Their machine text was identical on M5 Max and Xeon Platinum 8573C. Across ten workloads, each measured in 14 paired blocks, the medians of the workload time ratios were 1.004 and 0.991 respectively. The other 31 workers reproduced their previous C. The eligible corpus is **655,740 / 846,883** (1.2915×). Another **232,299 tokens** would have to come out to reach 2×. Restore the oracle and runtime receipts with `python3 scripts/artifacts.py restore logical-surface-retain-20261117 --from release`.

## Shared MPEG Layer III requantization

At [c0089d3b1](https://github.com/vive-code-lang/vive/tree/c0089d3b1590317d056ccb2b69b38fac153be7e4), the fixed-point and binary32 decoders share the 576-line requantizer. The frontend instantiates two byte orders, and the worker selects the order before entering the sample loop. A zero coefficient has the same representation in both orders. Table selection, the sign of escaped integer magnitudes and binary32 conversion stay explicit. Each original public entry, including the float module import, emits the measured C. The held initial implementation took 1.078× the prior Xeon time on all-zero fixed-point input. Giving zero its own store fixed this case but left alternating zeros and short runs slower on M5. Moving order selection outside the loop also recovered those workloads.

Twenty-eight paired workloads cover both sample formats, both byte orders, zero, small and escaped magnitudes, mixed input, trailing silence, alternating zeros and short zero runs. Per-workload median runtime was **0.666–0.878× on M5 Max** and **0.576–0.955× on Xeon Platinum 8573C**, across 21 paired blocks. Both hosts agreed with the previous implementation on 2,856 cases per format, including short inputs, partial scratch writes, output canaries and rejection. FFmpeg 8.1.1’s tables and scalar calculation independently matched 147,456 spectral words and eight guard refusals **per format**, in release and ASan/UBSan builds on M5. A deliberate sign fault was detected. The fixed and float frontend admission clocks went from 24.27 to 26.02 ms and from 24.97 to 26.69 ms on M5, respectively (25 alternating pairs). These times include process startup and admission. The two statically expanded byte orders increased the generated C in each isolated worker. We did not time the whole decoder or an incremental build in this experiment.

All 36 standard suite workers reproduced their preceding C. All 682 production roots admit. The corpus uses **655,318 / 846,883 tokens** (1.2923×), leaving **231,877 tokens** to reach 2×. Restore the native measurements, check clocks and oracle with `python3 scripts/artifacts.py restore logical-surface-layer3-20261117 --from release`.

## Protocol offsets and muxer registration rows

At [41c528589](https://github.com/vive-code-lang/vive/tree/41c528589dd5f2d05d374ebde87e9b65946236d4), four DefraDB protocol modules derive their offset arrays from the length of each encoded row. Their offset and payload words and all six public C exports match the preceding implementations exactly. FFmpeg’s 36 raw muxer registrations share numeric and text declarations. The 128 public tables match in their original declaration order, and the generated 10,453-byte C initializer header is byte-identical. Each of the ten deliberate metadata changes produced the same altered header as the preceding control. The table reader passed the four width cases, private lookup, refused lookup, UTF-8 row offsets and 65,536 individual native lookups. All 36 suite workers reproduced their preceding C. We did not take new runtime clocks for these source-only table changes.

All 682 roots passed admission. The eligible corpus uses **654,795 Surface tokens for 846,883 Core tokens**, or **1.2934×**, with **231,354** further tokens to remove. Restore the measurements and comparisons with `python3 scripts/artifacts.py restore logical-surface-row-tables-20261117 --from release`.

## Single-use arithmetic across public exports

At [ef053505b](https://github.com/vive-code-lang/vive/tree/ef053505b809b58442b60296af6929239efb2f09), 159 modules now put arithmetic at its immediately following use. The checked SSA distinguishes successive assignments to the same authored name. A join, address use or return can make the definition observable elsewhere. The source rewrites here only move total scalar arithmetic. We compared public workers in isolation and again with imports migrated together. All **540** inventoried public exports in the retained modules reproduced their prior C or their entire Clang object file on **both M5 and Xeon**. Four interacting MPEG audio modules changed a composed M5 object despite identical objects in isolation. Their previous source was retained.

All 682 roots admit. Four standard suite workers changed C and matched their previous machine text on both hosts. Six workloads passed all implementation checks with 14 paired blocks per host. The median of the per-workload time ratios was 1.021 on M5 and 0.998 on Xeon. The other 32 workers reproduced the previous C. This pass removed 2,638 eligible tokens. The corpus now uses **652,157 / 846,883** tokens (1.2986×), leaving **228,716** to reach 2×. Restore the root inventory, object comparisons and benchmark observations with `python3 scripts/artifacts.py restore logical-surface-ssa-expressions-20261117 --from release`.

## Imported fields and shared refusal handlers

At [91d17843b](https://github.com/vive-code-lang/vive/tree/91d17843b6a31b900574bc94b9a9d08c75aff8cf), 44 record operations in 11 modules bind fields by their declared names. A direct import provides the open record’s shape, including its generic field types. Another 102 procedures name a shared refusal handler. For example, WavPack can send a truncated residual to its existing stop path, and DefraDB can send an invalid store command to its rejection path. A forced refusal inside a record edit preserved its published field update. The same caller was rejected when the provider made the record private.

All 682 production roots admitted with their intended providers. We compiled the previous and current frontend readers separately and compared every elaborated declaration in their linked source snapshots. The only differences were three image-probe procedures. The 25 image exports yielded 22 identical C files. The remaining DDS, QuickDraw and SVG exports yielded byte-identical complete Clang objects at `-O3` on M5 and Xeon. All 36 suite workers reproduced the previous C. This wave has native-code identity evidence. No new runtime or rebuild timing was taken.

The 74 migrated production modules saved 1,052 eligible tokens. The corpus now uses **651,105 / 846,883** tokens (1.3007×), leaving **227,664** to reach 2×. Restore the inventories and target comparisons with `python3 scripts/artifacts.py restore logical-surface-imported-fields-recovery-20261117 --from release`.

## Shared row copies and scalar uses

At [ce3702bf6](https://github.com/vive-code-lang/vive/tree/ce3702bf6f4dccaeaeb42153fbba894130b14ff5), the row and packed transpose experiments import one opaque-pixel row copier. Their public workers reproduced all 30,342 and 78,520 bytes of their former generated C. Each passed 18,816 pixel comparisons and 15 atomic refusals on M5. Rebuilding the historical registered FFmpeg experiment with its original Core compiler and pinned source revisions reproduced all four arms across 12 cases.

A second attempt to share rectangle validation returned no scalar results. All four workers passed the same pixel and refusal controls on both hosts. The 37×29 eight-byte production case nevertheless went from 1.019× previous runtime on M5 to 1.238× on Xeon in separate paired runs. The bounds helper was held and each dispatch loop retains its local checks.

Another 50 modules now use total scalar computations at their consumer or pass a certified literal directly. We compared their 177 public exports after applying the rewrites together. All reproduced their original C or whole native Clang object on both architectures. Of the 36 benchmark workers, 33 reproduced C and the three changed DocID and NAL workers reproduced native objects on both architectures. These comparisons establish generated-code identity for the measured configuration. The mixed-workload clocks above cover the rejected rectangle experiment.

All 682 roots admitted. The scalar changes saved 315 eligible tokens. The row copier saved another 433 after charging its 481-token definition. The combined count is **650,357 / 846,883** (1.3022×), leaving **226,916** to reach 2×. Restore the inventories, host observations and held experiment with `python3 scripts/artifacts.py restore logical-surface-row-copies-scalar-uses-20261117 --from release`.

## Membership guards and image probes

At [eeddbbb74](https://github.com/vive-code-lang/vive/tree/eeddbbb740a9b6b24f42eb289e9dbdf46f5d2172), a guard on a literal set or half-open literal range lowers directly to the failure edge. The subject is evaluated once. A fixed range `1..33` uses the same comparisons as `0 < value, value <= 32`. Empty ranges still evaluate their subject and then refuse. A native caller exercised a stateful subject, the maximum word and an empty interval.

The initial GEM and XWD rewrites agreed with independent header predicates on 531 and 753 inputs. Ordinary successful inputs nevertheless ran 9.2% and 8.3% slower on M5. We compared alternate spellings after fixing the lowering, and retained ones that produced the prior native objects on both machines. The corpus also uses 59 half-open range guards and 409 direct tests of flags, masks and loop counters. Across all 682 roots, five lowered procedures changed. Their five affected public exports, including the transitive HTTP response caller, produced identical complete Clang objects on M5 and Xeon. All 36 standard suite workers reproduced the preceding C. Both machines passed the independent image oracles on the retained implementation.

The 221 migrated modules saved 1,432 eligible tokens. The corpus uses **648,925 / 846,883** (1.3051×), leaving **225,484** to reach 2×. The sixteen proposed modules now use **4,059 / 7,962** (1.96×). Restore the inventories, rejected timings and final object comparisons with `python3 scripts/artifacts.py restore logical-surface-membership-20261117 --from release`.

## Scoped fields, G.711, CRC and HTTP headers

At [7d81d1240](https://github.com/vive-code-lang/vive/tree/7d81d12400681642b7384b13ac1b79cc4f5826ee), the sixteen design examples use **3,919 Surface tokens against 7,962 Core tokens (2.03×)**. The full eligible corpus uses **647,695 against 846,883 (1.3075×)**. Reaching the project-wide target requires removing **224,254** more tokens. The counter now prints both scores and all three subsystem totals directly. All 682 production roots passed admission, and all 36 standard benchmark workers for 117 workloads reproduced the preceding C.

A scoped record pattern can bind declared field names with `with edit tree as ..` or rename a prefix or suffix. The checker compared every lowered declaration and instruction in the 56 migrated modules. The 276 replacements produced identical Core, including every failure edge. The native caller exercised a public generic alias and observed an edited field on both exits. The paired edition passed 247 admission and rejection fixtures, 23 bounded oracle inputs, 58 native storage programs and four native Rust inputs.

G.711 now derives the segment directly from the sample magnitude and extracts the sign, segment and fraction of each encoded byte once. The MSB-first CRC entry uses eight iterations. Four G.711 exports, two CRC entry exports, a caller observing both CRC words and seven FFmpeg CRC exports produced identical complete Clang objects on M5 Max and Xeon. Each installed FFmpeg matched both Vive encoders over all 65,536 inputs and both decoders over all 256 codewords. The M5 reference was FFmpeg 8.1.1 and the Xeon reference was 6.1.1. FFV1’s row decoder and run emitter now bind scalar and tuple results directly. Both row exports retained identical complete objects on both machines. The longer encoder rewrite changed the native object and was held.

The DefraDB HTTP parser compares URI literals exactly. It recognizes the three framing header names with the existing case-insensitive ASCII prefix routine, including the colon. Other field names still validate every token byte. Replacing the original table with literals alone made the Xeon stock parser’s mixed workload 4.7% slower. The retained version avoids a second traversal of recognized names. Across nine complete, rejected and mixed request workloads, the median of 24 paired candidate/control runtime ratios was 0.882–0.968 on M5 and 0.914–0.996 on Xeon. Each machine checked 4,563 truncated or complete requests and 99,966 additional observations across the three public parsers. The held-out set covered case variations, every byte at every header-name position, duplicate names, value bytes and refusals. Every result flag and output word agreed, including the outputs on refusal.

Restore the per-host observations, trial implementations, timings and inventory with `python3 scripts/artifacts.py restore logical-surface-scoped-fields-20261117 --from release`.

## Byte sets and schema name matching

At [f70004d26](https://github.com/vive-code-lang/vive/tree/f70004d26b46b518fc546b8559965d0ccdc604a4), HTTP field names and Y4M dimension tags use byte membership directly. A parser can write `tag in "WH"`. The word is evaluated once. Small sets lower to comparisons, and denser sets use portable word masks after checking the extent. The native caller exercised all byte values, 256 and the maximum word, with a side effect on its subject. All public HTTP and Y4M exports reproduced the prior complete objects on M5 and Xeon. Four other source candidates changed native objects and were held. The candidate inventory includes all 27 exports across the six modules.

DefraDB now matches its 21 predefined schema names directly. Calls still distinguish the ten scalar fields, four reserved types and seven aggregate fields. Other names remain available, including names with a different case. Both machines compared the previous and current flags and all result words on 31,755 calls. Six affected public entry points ran 24 paired blocks each for predefined, unknown and mixed names. Median runtime ratios were **0.145–0.608 on M5** and **0.129–0.688 on Xeon**. The direct three-name scalar decoder and GraphQL envelope rewrite were evaluated separately. The original scalar decoder remains faster in the Xeon measurements. The GraphQL experiment improved the JSON envelope but produced inconsistent results on the operation-name workload, so it also stays out of the production change.

The production corpus uses **647,597 / 846,883 tokens (1.3077×)**. The 16 design examples use **3,919 / 7,962 (2.03×)**. At this revision all 682 roots pass admission and the 36 workers for all 117 standard benchmark shapes retain identical generated C. Restore per-host clocks, object comparisons and held alternatives with `python3 scripts/artifacts.py restore logical-surface-byte-sets-registry-20261117 --from release`.

## Result places introduced by direct calls

At [133ec2305](https://github.com/vive-code-lang/vive/tree/133ec23055e32ee8b3d5006fde45bec14767197d), a direct frame call can introduce the local that receives a result. The callee supplies its type and declares whether the local remains live on refusal. For example, B-tree length and hash-map insertion can return a local that the caller first names in the call. Source authors removed **516 separate bindings across 177 modules**. A native caller received an explicitly specialized generic value on both exits and its second result on success. A second caller unpacked two returned owners, read the first and released both. The first corpus admission exposed a bug in handling the anonymous `_`. The final compiler preserves separate anonymous result storage and admits all 682 roots.

The 127 modules with identical checked instructions retain the same slot positions, occupancy and ordered unwind actions. The other 50 modules matched after renumbering slots and reproduced C or complete native objects for all 171 of their public exports on M5 and Xeon. A further 26 modules drop unused outputs directly with `_`. All 97 public exports in that group also retained C or complete native objects on both hosts. The full suite reproduced the preceding C for 34 of 36 workers. Both changed workers, NAL formatting and LWW fields, retained identical complete Clang objects on both hosts.

On M5 Max, fresh compiler processes loaded and checked one module with 64, 256 or 1,024 call sites, each with both a normal and a partial-result continuation. Median explicit/inferred milliseconds were **28.77/28.75**, **36.56/36.14** and **71.31/69.07**, from 16 paired measurements per size. These are compiler wall times. The native object comparisons above cover execution.

The eligible corpus uses **646,211 / 846,883 tokens (1.3105×)**. The sixteen design examples use **3,915 / 7,962 (2.03×)**. The full 2× target is **222,770 tokens** away. Restore the raw observations with `python3 scripts/artifacts.py restore logical-surface-inferred-call-results-20261117 --from release`.

## Conditional operands and hash-map capacity planning

Conditional word expressions can appear inside arithmetic, comparisons and call operands. The selected arm runs once. A native Core caller observes the old enclosing destination if an arm refuses, even when the call in that arm has already updated another place. Applying this to ASCII conversion, BMP rows, FFV1 slice footers and the G.711 codecs preserved the generated C or complete native object for all 13 tested public exports on M5 Max and Xeon. All 36 standard suite workers retained their generated C across 117 cases. All 682 production roots passed admission.

A separate hash-map capacity experiment rounded the requested live count directly to the next admissible power of two. It matched 38,440 word comparisons and 26,832 owning-map comparisons per host. Large reserve requests became faster. Growing by one capacity step took 1.19× the original time on M5 Max and 1.50× on Xeon. On Xeon the owning small-map caller took 1.19×. Production retains its doubling loop.

At [b6eb759c1](https://github.com/vive-code-lang/vive/tree/b6eb759c13da02fd58d5e669541f0629d139f51c), the complete eligible corpus uses **646,182 / 846,883 tokens (1.3106×)**. Its remaining gap is **222,741 tokens**. The sixteen design examples use **3,911 / 7,962 (2.04×)**. Restore both host receipts with `python3 scripts/artifacts.py restore logical-surface-conditional-operands-20261117 --from release`.

## Storage properties and scalar expressions

At [ebe436300](https://github.com/vive-code-lang/vive/tree/ebe436300bc1e6335a61ba8df16cca4e508d0f33), 269 length and capacity reads use their receiver’s properties. All 60 modules matched the prior checked instructions, slot types, occupancy and unwind actions. A sparse store alias returned its occupied count and reserved capacity. A record declaring fields with the same names returned its own values. Nine modules exposed the exclusive-child length lowering during the trial. The final comparison includes all nine, including slice sorting and mutable row splits.

The production rewrite composes 280 scalar assignment sequences across 114 modules. It preserves evaluation order and only moves a destination write past operations that cannot refuse. All 327 public exports from these modules reproduced the prior complete Clang objects on M5 Max and Xeon, with all migrated dependencies present. A WebP entropy export matched in isolation and changed in the combined M5 build. Its three contributing modules retain their previous forms. The 36 suite workers cover 117 cases. Twenty-seven reproduced C. Nine reproduced complete machine objects on both hosts. All 682 roots passed admission.

The eligible corpus uses **645,197 / 846,883 tokens (1.3126×)**. The 16 original sample modules use **3,911 / 7,962 (2.04×)**. Reaching 2× on the full corpus requires **221,756 fewer tokens**. The release contains per-file qualification, object comparisons from both hosts, and the token ledger. Restore it with `python3 scripts/artifacts.py restore logical-surface-storage-arithmetic-20261117 --from release`.

## Nested collection fields

At [47fd2bc43](https://github.com/vive-code-lang/vive/tree/47fd2bc43c6c8dc6528328fc4c1100bb390072d8), code can read `drain.entries.cells.len` or borrow `&entry.state.key` directly. A field selected inside an edit scope starts from its opened storage. The frontend visits each field in order, and Core checks visibility, the final type and the original loan root. Seventeen production modules use this form. B-tree insertion, removal and hash-map reservation also forward the opened fields by name. The latter two modules reproduced their checked instructions, slot types, occupancy and unwind actions before and after forwarding.

A native caller observed a three-level record's scalar field and sparse-store size and capacity, including from an opened root. All 80 tested worker specializations across the 17 modules matched C or complete Clang objects on M5 Max and Xeon. These include word and owning-element instantiations. The stock 117-case catalog reproduced C for 34 of 36 workers and complete objects for both B-tree workers on both hosts. All 682 roots passed admission.

Fresh M5 frontend processes checked modules containing 64, 256 and 1,024 three-level property reads. Median named-loan/direct-path compiler wall times from 12 pairs per size were **29.34/27.89 ms**, **41.08/34.05 ms**, and **88.44/62.78 ms**. Native execution is qualified separately by the object comparisons.

The eligible corpus uses **644,581 / 846,883 tokens (1.3139×)**. Reaching 2× requires **221,140 fewer tokens**. The 16 design examples still use **3,911 / 7,962 (2.04×)**. Restore the raw evidence with `python3 scripts/artifacts.py restore logical-surface-nested-storage-20261117 --from release`.

## Alternatives in literal match arms

At [9c8ef870b](https://github.com/vive-code-lang/vive/tree/9c8ef870bd93b5d1eee9036d6f66dd01de7ed580), DefraDB's schema registry names its three classes once. FFmpeg groups H.264 coefficient contexts and the color spaces with identical lookup coefficients. A side-effecting native caller exercised overlapping word and byte alternatives, different string lengths and the default. It observed the first matching result and one evaluation of the subject.

The first byte lowering shared every arm destination. All 31,755 SDL observations agreed on each host, but one Xeon workload over unresolved names took 1.71× its previous time. The shipping frontend keeps an immediate constant return next to each successful byte comparison. All six SDL exports now reproduce their earlier generated C byte for byte. Across all four modules, twelve of fifteen measured exports retained C and three retained complete Clang objects on both M5 Max and Xeon. The full suite retained C for 35 workers and complete machine objects for the swscale worker. All 682 production roots passed admission.

The corpus uses **644,384 / 846,883 tokens (1.3143×)**, with **220,943 tokens** still needed to reach 2×. The 16 design examples use **3,911 / 7,962 (2.04×)**. Restore both host receipts with `python3 scripts/artifacts.py restore logical-surface-match-alternatives-20261117 --from release`.

## Complete frames at statement calls

At [b3d8c2c3c](https://github.com/vive-code-lang/vive/tree/b3d8c2c3cbbf613b6ae78b1b362ce8de2a13e752), a statement can supply every input and vacant destination of a visible expanded frame using ordinary call notation. For example, `btree_read_len(tree, n)?` binds the returned word directly to `n`. The frontend still interprets a call with just its live inputs as an expression. A native caller specialized a generic owner-returning call, recovered its declared value on refusal and used two independent discarded results.

Production removed redundant physical-call markers at **838 sites in 225 modules**. All 225 produced identical checked instructions, slot types, occupancy and unwind actions. This includes the sequential recode driver with its maintained fixture. All 682 roots passed and the 36 standard workers retained identical generated C across 117 cases.

On M5 Max, 12 paired fresh-process measurements per size checked 64, 256 and 1,024 partial-result calls. Median explicit/ordinary call times in milliseconds were **28.45/28.90**, **36.67/37.19** and **70.68/72.05**. The extra 1.37 ms in the largest compiler workload is separate from native execution.

The eligible corpus uses **642,785 / 846,883 tokens (1.3175×)**. Reaching 2× requires **219,344 fewer tokens**. The 16 design examples use **3,911 / 7,962 (2.04×)**. Restore the checked-code and compiler receipts with `python3 scripts/artifacts.py restore logical-surface-complete-frames-20261117 --from release`.

## Parallel scalar bindings

At [0c8d8e970](https://github.com/vive-code-lang/vive/tree/0c8d8e97015214cb4816125714f7a8cfd8b538cd), scalar expression tuples introduce locals in the same scope as ordinary assignments. Code on opposite sides of a branch can initialize the same destinations before a join. The frontend parses the first right-hand expression to distinguish a single call returning several values from a tuple of word expressions. The native caller exercised both branches, a generic call with two type arguments, and a comparison followed by another tuple element.

The migration expressed **3,962 independent assignments as 1,577 tuples** across **409 modules**. The original trial found branch-local destinations that became unavailable after a join. After correcting scope, all 409 modules reproduced their checked instructions, slot types, ownership states and ordered unwind actions. The threaded recode driver used its maintained frame-binding fixture. All 682 roots passed and all 36 standard workers retained identical generated C across 117 cases.

The eligible corpus uses **640,400 / 846,883 tokens (1.3224×)**, still **216,959 tokens** above the 2× budget. The 16 original design examples use **3,911 / 7,962 (2.04×)**. Restore the per-module observations with `python3 scripts/artifacts.py restore logical-surface-scalar-tuples-20261117 --from release`.

## Typed floating expressions

At [85c46ef24](https://github.com/vive-code-lang/vive/tree/85c46ef24447e5e4d43b046ff7baf8594318bfcb), 17 stdlib and FFmpeg modules use declared binary32 and binary64 operands directly. The migration replaced 302 arithmetic and representation operations. The biquad histories now copy floating values directly. The native caller exercised binary32 rounding, binary64 arithmetic, and the bit-preserving copy of negative zero. Accumulations that require a fused operation still call `fp.fma`.

Before the history simplification, 16 of 17 modules reproduced the checked graph exactly and the rational module reproduced it up to slot renaming. Its two exported rational workers reproduced their C or complete objects on M5 Max and Xeon. The final binary32 and binary64 biquad history workers reproduced their previous complete objects on both hosts. All 682 roots passed admission and the 36 standard workers for 117 cases reproduced their C.

In 12 alternating pairs of fresh M5 compiler processes per size, the median explicit-operation/expression check times were 27.71/27.30 ms for 64 procedures, 34.86/32.58 ms for 256, and 64.67/55.83 ms for 1,024. Native code identity and compiler wall time were checked separately. This wave did not retime native workloads.

The eligible corpus uses **639,609 / 846,883 tokens (1.3241×)**, **216,168 tokens** above the 2× budget. The 16 examples use 3,911 / 7,962 (2.04×). Restore the receipts and the per-module token counts with `python3 scripts/artifacts.py restore logical-surface-floating-expressions-20261117 --from release`.

## End local loans at last use

At [eece6a7bb](https://github.com/vive-code-lang/vive/tree/eece6a7bbbf07d1a677ef55a6ccc57433e45e11b), 134 procedures in 44 production modules omit 298 explicit releases of local shared references. Core already follows both call exits, reborrows and loop edges, ending a dead loan after its final use. It still requires each owning value to meet its exit obligations. A B-tree lookup can now release its key and tree references this way while continuing to return the same owners or error payloads.

The first trial removed 349 releases. Seventeen procedures retained their original spelling because at least one specialization changed its object or required a provider absent from the synthetic caller. After restoring those sources we regenerated all 204 retained scalar and owning specializations with the changes applied together. Their complete Clang objects matched on M5 Max and Xeon. All 682 roots passed. Of the 36 workers covering 117 benchmark cases, 31 retained the same C and the other five retained their full objects on both hosts.

A separate experiment put the common transpose geometry and traversal in a generic procedure with a statically bound tile-copy method. All four variants and their controls passed 18,816 pixel observations and 15 atomic refusals per build on each host. In 16 alternating paired timings per case, the production 3×17 rectangle with one-byte pixels took **1.073×** as long on M5 Max and **1.184×** on Xeon. Production retains its existing pixel loops.

The eligible corpus uses **638,497 / 846,883 tokens (1.3264×)**. It needs **215,056 fewer tokens** for 2×. The original sixteen examples use 3,911 / 7,962 (2.04×). Restore the native receipts, the held candidates and the transpose experiment with `python3 scripts/artifacts.py restore logical-surface-local-loan-ends-20261117 --from release`.

## Restore occupied entries through scoped edits

At [320b54cc9](https://github.com/vive-code-lang/vive/tree/320b54cc9c36aef7eae1a7ddf9246af13a8d4a72), returning a B-tree mutable entry to its iterator or closing an occupied hash-map entry restores each record through its edit scope. A failed bucket insertion returns the original entry and value. Removing an occupied map entry closes the probe-chain hole in the same scope. All six word and owner specializations reproduced their C or complete native objects on M5 Max and Xeon. The candidate for advancing a B-tree entry and the candidate for inserting a vacant hash-map entry changed their objects and retain their earlier source.

On M5 the B-tree oracle compared 6,431 histories against Rust 1.88, including 53,616 replacements, 1,098 refused replacements and 186 complete frames in the reference executor. The sanitized map oracle checked 8,530 map custody and 326 partial-drop histories, 51 reference cases and three static refusals. Two stale expectations in the map harness were repaired. A zero reservation allocates its first backing on the first insertion, and the borrowed-key rejection now uses that key after the proposed move so its loan remains live. All 682 roots admitted and all 36 standard workers produced identical C.

A second transpose experiment kept the full traversal and dispatch in one generic worker, with static policies only for the square and partial-row kernels. Sharing its three implementations saved 1,098 tokens after charging the shared module. Each build passed 18,816 pixel checks and 15 refusal checks on each host. All sixteen production cases ran faster on M5, with median time ratios ranging from 0.757 to 0.966. On Xeon the 37×29 eight-byte case took 1.096× as long. This candidate stays out of production.

The full corpus uses **638,435 / 846,883 tokens (1.3265×)**, **214,994 tokens** above the target. The sixteen examples use 3,911 / 7,962 (2.04×). Restore the histories and both host measurements with `python3 scripts/artifacts.py restore logical-surface-entry-restoration-20261117 --from release`.

## Floating return expressions

At [ef4852be1](https://github.com/vive-code-lang/vive/tree/ef4852be139198622b706dc971ff205f0f1d4eec), logical functions return floating expressions directly. A private finite float family admits the same expression at both precisions. Simultaneous assignments to declared floating places snapshot both operands before publication. The native caller exercised an actual float swap, both concrete family instances, binary32 rounding and negative-zero preservation.

The two split MP3 antialias butterflies each use one expression with two rounded products. Both biquad precisions now use an explicitly ordered sum of products. For both antialias bodies, the two biquad sums and the two complete biquad entry workers, the C or complete native object matched on M5 Max and Xeon. All 682 roots admitted and the 117-case suite's 36 workers retained their C. A different experimental rewrite introduced precision-dispatch helpers in a biquad arithmetic family. It increased the complete module from 190 to 227 eligible tokens and was discarded.

The complete production corpus uses **638,327 / 846,883 (1.3267×)**, with **214,886 tokens** still needed for 2×. The sixteen examples use 3,911 / 7,962 (2.04×). Restore the checked graphs and two-host comparisons with `python3 scripts/artifacts.py restore logical-surface-float-results-20261117 --from release`.

## Production runtime against original Core

At [f0a4af253](https://github.com/vive-code-lang/vive/tree/f0a4af2533da7c7fe3089d4f5e24bf900a29ceb9), 196 procedures in 125 modules compute 333 single-use word values directly at their use. The checked SSA graph identified each definition and its only consumer. Moving across another statement was allowed only for independent, total scalar computations. The retained 200 word and owning specializations reproduced their C or complete Clang objects on both hosts when tested together. Within this wave 25 of the 36 standard workers retained their C, and the remaining eleven retained their objects. All 682 roots passed. The eligible count is **636,656 / 846,883 tokens (1.3302×)**, **213,215** above the 2× budget. The sixteen examples use **3,906 / 7,962 (2.04×)**.

The cumulative comparison uses the [original Core revision](https://github.com/vive-code-lang/vive/tree/5829dba0b02769b14998b22ce41e462879da5f14) and the published production revision above, with identical case definitions. Both hosts matched all four correctness controls on all 117 cases. Twelve interleaved timing blocks per case gave a median of the per-case current/original runtime ratios of **0.9980 on M5 Max** and **0.9998 on Xeon Platinum 8573C**. Lower is faster. Compiling both versions under the same input filename yielded identical complete worker objects for 18 of 36 on M5 and 21 of 36 on Xeon. The Linux run links Clang's compiler builtins when a Rust baseline incorporates C providers, which resolves the native CRC provider's CPU-feature symbol.

Four cases with changed binaries had a slower first-run paired interval. Each was repeated in six cohorts of 32 blocks, crossing three seeds with both library orders. The table gives the median of those six per-run ratios, always oriented current/original.

| Case | Host | Initial ratio | Repeat ratio |
| --- | --- | ---: | ---: |
| B-tree set retain half | M5 Max | 1.1235 | 1.0004 |
| B-tree set retain all | Xeon | 1.0443 | 0.9947 |
| Empty owning hash set | Xeon | 1.0635 | 1.0081 |
| Word queue phase fill | Xeon | 1.0120 | 0.9990 |

The empty-set repeat ratios span 0.992–1.024. Testing a size check before hashing made an empty lookup faster but slowed reserved-set workloads by 13.8% on M5 and 3.2% on Xeon compared with the shipping implementation. Inlining the backing initialization also slowed the Xeon empty case. Both candidates remain outside production. These measurements leave a small unresolved Xeon empty-set difference. Restore the raw timing blocks, correctness checks and held experiments with `python3 scripts/artifacts.py restore logical-surface-production-runtime-20261117 --from release`.

## Encoder and sequence ownership transitions

At [3b79ca631](https://github.com/vive-code-lang/vive/tree/3b79ca631c6b15cad2031a3af117295479060fae), the FFmpeg encoder shares frame and packet acquisition, receipt and ordered release across the corresponding nominal types. The checked procedures matched by name, including their instructions, live places and unwind order. The complete MPEG-4 driver retained identical C on both hosts. The custody fixture admitted 152 procedures and rejected all seven invalid lifecycles. The module uses 2,293 eligible tokens, down from 2,436.

Vector and deque clone-resize now use the same declaration family. Each row selects the actual reserve or insertion operation, including `buffer.put` for an already reserved vector. This preserves the call and failure edges and the release order of each collection. The module uses 810 tokens, down from 980. All of its checked graphs matched. Against the independent Rust control, the M5 run passed 530 normal and 325 denied vector histories, and 1,810 normal and 613 denied deque histories. The run also checked 44 vector and 76 deque histories with the reference executor. A proposed sharing of channel closure saved two tokens and was left out.

All 682 roots passed admission. All 36 suite workers for 117 cases retained the C from the preceding production timing run. The 250 positive and rejection fixtures, 23 bounded oracle inputs, 58 native storage programs and four Rust-host inputs passed at specification draft 244 / contract 256. The eligible corpus uses **636,343 / 846,883 (1.3309×)**, with **212,902** tokens still to remove. The sixteen examples use 3,906 / 7,962. Restore these observations with `python3 scripts/artifacts.py restore logical-surface-protocol-families-20261117 --from release`.

## Immutable table and single-use place reads

`table[index]` reads a word once and publishes it on success. `for value in table.rows[row]` reads the two declared endpoints, then visits each element in order. These forms work with local and imported tables. An empty row visits no elements. An invalid row refuses before entering the body. The native caller checked an empty row, a missing row, the maximum word, a failed read into an already initialized place and `continue` within a row. Draft 245 / contract 257 passed 250 positive and rejection fixtures, 23 bounded oracle inputs, 58 native storage cases and four Rust-host inputs.

The retained 46 table migrations in 32 modules reproduced their complete Clang objects on M5 Max and Xeon Platinum 8573C. One of these is DefraDB's collection metadata fragment writer. Thirteen further procedures were held. Three held row-writer candidates matched the independent byte oracle on all 66,560 normal, short-buffer and invalid-row cases per host. The mixed complete JSON syntax writer took 1.091× its previous time on M5 and 1.040× on Xeon. The REST scalar writer with short destinations took 1.064× on Xeon. The GraphQL point writer with complete mixed destinations took 1.025× on Xeon. Each ratio is the median of 32 paired runtime blocks. All three keep their earlier production loops.

At [195d4f1cc](https://github.com/vive-code-lang/vive/tree/195d4f1cc834c52021d619ad591943efa30c8fbd), 356 procedures across 209 modules read 552 lengths, capacities and elements directly at their only consumer. The checked SSA identified each scalar use. The migrated read occupies the first evaluated operand or follows only a literal or a live word, preserving the refusal point. The retained 391 specializations reproduced their complete native objects on both targets. Each wave checked all 682 production roots and the 36 standard workers for 117 workloads. In the first wave 33 workers retained their C and the other three retained their complete objects on both targets. In the second wave 26 retained their C and ten retained their objects on both targets. These comparisons use the preceding revision's worker in each case. The previously published whole-suite clocks cover the cumulative path through these migrations.

The corpus uses **633,503 / 846,883 eligible tokens (1.3368×)**, leaving **210,062 tokens** to reach 2×. The 16 sample modules use 3,906 / 7,962. Restore the source and native comparisons, counts and writer timings with `python3 scripts/artifacts.py restore logical-surface-table-place-reads-20261117 --from release`.

## Shared filter custody, transpose policies and hash directories

At [f33038694](https://github.com/vive-code-lang/vive/tree/f330386946300d2c6b9c91f132c4d55035f9a936), HEVC and VVC instantiate one Annex B declaration family. Each module owns its host leaves. Its own foreign grant permits the install and filter exports, and a grant to the family definition alone refuses. Abandoning the staged header or output was rejected for each codec. All eleven wire mutation controls admitted with the updated Surface sources. Their full FFmpeg command-line intervention runs were not repeated. The four complete install/filter C exports matched their originals byte for byte.

The production and compact transpose variants share the tiled traversal and name their RGBA workers. A static boolean chooses each variant’s original tile test. Both complete C exports matched. Replacing the two tests with an equivalent single comparison preserved 18,816 pixels and 15 atomic refusals per implementation on each host, but took 1.193× and 1.182× as long on the two six-byte Xeon workloads. The static variant preserves the original instructions for both cases.

In a 48-instance package, changing the shared family body rebuilt the same 48 procedures as editing all explicit definitions. The no-op build rechecked and reoptimized zero procedures in either arm. Reference and native results agreed before and after the edit, moving from 1,464 to 1,512. Elapsed times for this single local run are in the receipt. The arms ran in sequence and the cold times cannot isolate a frontend speedup.

Owning hash-set lookup checks whether the bucket directory exists before following links. A zero link remains an ordinary miss. A corrupt index into an existing directory remains a fault. Both typed-key and borrowed-byte lookup share the same link reader. Four crossovers of 24 timing blocks covered seven complete lifecycles per host, reversing the candidate and incumbent arms for each seed. Against original Core, empty lookup took **0.968× on M5 and 0.969× on Xeon**. Xeon growth and growth just past a power of two were **1.011× and 1.010×**. The other five Xeon medians were 0.947–0.988×. M5 medians across the seven cases were 0.957–1.000×. These are medians of the four per-cohort ratios. The earlier full-suite comparison covered the unchanged workers. This trial replaces its separate empty-set result. It leaves the small Xeon growth differences open.

The owning-collection sanitizer gate passed 11 misuse refusals, allocation denial, full collision, retained original addresses and unwind cleanup. The replace gate checked 1,131 stock Rust cases, 1,211 native histories, 97 Reference cases and 8,500 owner histories. Borrowed packed-key operations passed 461 native hash observations, four groups of 1,180 native map/set lookup and removal cases, and 252 reference cases. All 682 source roots passed. The six migrated filter and transpose C exports matched, and the only changed standard suite worker after the place-read wave was the separately timed owning hash-set worker.

A further 58 procedures in 52 modules bind the value on both sides of a branch directly at its join. These migrations removed 256 source lines and 693 eligible tokens. All 58 native witnesses reproduced their preceding objects on both hosts. All 36 standard workers reproduced their preceding C.

The four shared implementation modules count once, at 3,152 tokens together. The eligible corpus is **631,611 / 846,883 (1.3408×)**, still **208,170 tokens** above 2×. The original sixteen examples use 3,906 / 7,962. Restore the host-grant controls, package results and runtime samples with `python3 scripts/artifacts.py restore logical-surface-declaration-families-20261117 --from release`.

## Shared initialization, transactional batches and ordered search

At [136910671](https://github.com/vive-code-lang/vive/tree/13691067167fe9a38e2ad32d12791b14d7634ee9), 501 chains across 241 production modules evaluate a word once and publish it right to left. A refused expression preserves the destinations and retains explicit edits performed during evaluation. All 241 modules reproduced the previous checked instruction order, slot types, occupancy and unwind graph. All 36 standard workers reproduced their previous C. The DefraDB collection and registry now share the staged batch loop, rollback and final publication. FFmpeg shares the RGB24 tile and H.264 chroma traversal while preserving the fast disjoint plane loop and ordered writes to overlapping planes. Seven complete C exports matched their predecessors.

The runtime sample compared these production sources with original Core at `5829dba0b`. All 117 workloads passed checksum verification for Core, Surface, Clang C++ and Rust on M5 Max and Xeon Platinum 8573C. The median of the 117 per-workload Surface/Core runtime ratios was **0.9969 on M5 and 0.9996 on Xeon** over 12 paired blocks. Eighteen of 36 complete native objects on M5 and 21 on Xeon matched original Core byte for byte. The prepared compiler records a dirty Core directory because the two specification editions were pending. Its compiler and runtime sources matched the named revision.

Four first-pass intervals placed Surface above Core on workers with changed objects. For each, six 32-block runs compared the same binaries with three seeds and both arm orders. The table reports candidate/Core, with reversed arms normalized before taking the median.

| Workload | Host | Median of six ratios | Lowest–highest |
| --- | --- | ---: | ---: |
| Owning hash-set singleton | M5 Max | 0.8953 | 0.8626–1.1326 |
| Native SHA-256 parent | Xeon | 1.0004 | 0.9993–1.0022 |
| Owning hash-map growth | Xeon | 0.9980 | 0.9924–1.0041 |
| Reserved owning hash set | Xeon | 0.9891 | 0.9781–0.9962 |

The earlier four-crossovers study still has two Xeon hash-set growth results near 1.01×. Each workload has a separate timing record. The aggregate supplies no per-workload guarantee. Compiler and rebuild timings from earlier frontend studies remain under their named revisions.

At [7bf75076d](https://github.com/vive-code-lang/vive/tree/7bf75076d2cc763fcf7e0b2a2c6d8a9c781b573e), the deque and slice bisect the same contiguous run. The ring supplies its run selection and converts the physical index back to a logical index. Ordinary and mandatory projected keys share traversal and retain their respective settlement operations. The complete slice, word deque, owning deque and simple projected-key C exports matched. Rust replay covered 9,948 search cases and 51,185 comparisons. Mandatory projection replay covered 3,753 ordinary histories, 1,354 denials, 1,083 membership cases and 199 reference queries. Two wrong-origin uses refused during checking and export. All 682 roots passed at this revision. All 36 suite workers reproduced the C used in the two-host timing run.

The six shared implementation modules cost 4,070 eligible tokens. The production total is **628,597 Surface / 846,883 Core (1.3473×)**. The 16 example modules use 3,903 / 7,962. Restore the traces, checked-graph results, per-host timings and candidate comparisons with `python3 scripts/artifacts.py restore logical-surface-production-136910671-20261117 --from release`.

## Lexical procedure names and hash-set growth follow-up

At [ab0b244bb](https://github.com/vive-code-lang/vive/tree/ab0b244bb357c9f950c5d6995668775f6507c7da), 383 modules use namespaces to share a procedure-name prefix. All 4,614 lowered declarations matched their originals, including each generic body, table, field name and external C symbol. Each module's checked procedures retained their instructions, slot types, occupancy and cleanup. All 682 roots passed. The 36 complete workers produced identical C to the revision used for the 117 native timing cases.

A separate package published 64 helpers and one caller. Both spellings checked 65 procedures on a cold build, zero on a repeated build and one after a helper edit. Both native products returned 2,208 before the edit and 2,209 after it. The one-helper rebuild took 365.7 ms with explicit names and 352.1 ms with namespaces on M5. These are single rebuild observations. Eight alternating complete checker runs gave median explicit/namespaced times of 25.99/26.03 ms for 64 helpers, 31.27/32.64 ms for 256 and 78.12/78.36 ms for 1,024.

Six more Xeon crossovers on the shipping worker put ordinary hash-set growth at 1.0084× original Core and growth immediately past a power of two at 1.0070×. A candidate moved the unchanged-capacity test out of rehash and into the reserve/shrink callers. Its ordinary Xeon growth improved to 0.9952× but reserved sets regressed to 1.0146× and the M5 singleton reached 1.0949×. The production sources retain the earlier implementation.

The corpus uses **621,696 Surface / 846,883 Core (1.3622×)**, still 198,255 tokens above 2×. The 16 examples use 3,855 tokens against 7,962 in Core. Restore the declaration comparisons, package timings and per-host crossover samples with `python3 scripts/artifacts.py restore logical-surface-namespaces-20261117 --from release`.

## Dense hash-set growth and scalar expressions

When a hash set grows with every slot occupied, its resident indices already equal their compacted indices. The set allocates the replacement directory, reserves its existing slot array, then borrows each key to rebuild its chain links. Allocation refusal releases the staged directory and preserves the original owner. A shrinking table or one with holes uses the existing compaction path. The Rust comparison checked 1,131 stock cases, 1,211 native histories, 97 Reference cases, 8,500 original-owner histories and all 15,367 physical slot transitions in those histories. The previous model expected 4,488 additional take/put operations during growth. The observed original addresses, allocation counts and failure results still matched. Borrowed packed lookup also passed 461 hash and four groups of 1,180 native observations and its Reference cases.

Four interleaved runs of 24 blocks per host compared the original Core, preceding Surface, candidate Surface, Clang C++ and Rust on seven whole-set lifecycles. Each seed ran in both candidate/incumbent orders. Relative to original Core, ordinary growth measured **0.9689× on M5 and 0.9802× on Xeon**. Growth just after a power of two measured **0.9490× and 0.9862×**. All seven median ratios were at or below 1.000× on both hosts. The complete readout includes reserved, singleton, empty and 4,096-key workloads. Four crossovers measure these binaries and inputs.

At [73539cef8](https://github.com/vive-code-lang/vive/tree/73539cef8bc2b9bf5641ec74b47eb8a84a1c7d61), 197 procedures across 121 modules also combine consecutive word assignments. Each retained procedure had a complete matching native witness on both targets. The qualification excluded 38 procedures lacking a matching witness. Seven standard workers changed generated C while reproducing both targets' objects. The other 28 workers kept identical C. The owning hash-set worker was the only one with new native code. Its seven workload timings above update the full-suite comparison at `136910671`.

The full corpus is **621,156 Surface / 846,883 Core (1.3634×)**, leaving **197,715** tokens for 2×. Restore the object comparisons and crossover measurements with `python3 scripts/artifacts.py restore logical-surface-dense-growth-20261117 --from release`.

## Shared statements in search, codecs and assembly

At [9aa4c44f4](https://github.com/vive-code-lang/vive/tree/9aa4c44f47062a647a9d7d027e6869d5246a6d83), the vector order-statistic and mutable-slice sort implementations share the three-way pivot traversal. Each retains its own comparator ABI, including the point at which a stateful policy returns and releases a fresh comparison result. Tiled, compact, packed and row-only transpose implementations share the same geometry and keep their own original tile policies. The four transpose exports and four sort/selection exports reproduced their previous complete C. The two SHA-256 assembly targets share one definition of their round constants, with no new data exclusion.

Eight other fragments express sample reconstruction, biquad coefficient admission, YUV plane extents, chroma clipping, directional slice publication and related operations. All 84 non-import declarations in the 13 existing affected modules matched their preceding source instructions. All 682 roots passed. All 36 complete workers reproduced the C used in the preceding runtime qualification. A native Core caller checked exact partial reads and cursor publication on a short input through a nested fragment.

A no-op package build checked and optimized zero procedures. Editing one shared fragment rebuilt 48 affected procedures and moved the native result from 1,464 to 1,512. Editing the 48 separately authored bodies produced the same result and rebuilt the same procedures. Those single edit-to-linked-product observations were 573.6 and 569.3 ms on M5. The source counter charges all eight shared modules, at 4,761 tokens. The eligible production total is **619,167 / 846,883 (1.3678×)**, leaving **195,726** for 2×. Restore the measurements and lowering comparisons with `python3 scripts/artifacts.py restore logical-surface-fragments-20261117 --from release`.

## Direct frame operands

At [206ecef57](https://github.com/vive-code-lang/vive/tree/206ecef573dd86fe04b448b4b9b5da53df6f8e89), 9,123 standalone operations across 589 modules pass simple places, literal values and forwarded frame slots directly. This removes 24,779 authored tokens. The 587 separately loaded modules reproduced all 5,925 original declarations and their Core instruction words. The sequential and threaded transfer modules reproduced the corresponding declarations in their intended fixture configurations. A native caller observed both the declared error payload and the edits performed before an error. Static-row expansion preserves the original argument boundary when substituting a longer or shorter name.

All 682 production roots passed, and all 36 complete benchmark C workers matched the preceding revision. In eight alternating checker runs on M5, median times for parenthesized/direct spellings were 26.45/25.78 ms at 64 helpers, 29.91/30.17 ms at 256, and 49.37/48.64 ms at 1,024. A one-helper edit checked and optimized one procedure in both packages, and the linked result moved from 2,023 to 2,024. Single edit-to-linked-product times were 360.8/349.2 ms. Neither no-op build checked or optimized a procedure.

Production uses **594,388 / 846,883 eligible tokens (1.4248×)**. The 16 samples use 3,833 / 7,962. The corpus remains 170,947 tokens above the target. Restore per-module comparisons, qualification and timing samples with `python3 scripts/artifacts.py restore logical-surface-place-statements-20261117 --from release`.

## Full native comparison after the call migration

At [206ecef57](https://github.com/vive-code-lang/vive/tree/206ecef57), all 117 workloads passed checksum verification against original Core at `5829dba0b`, Clang C++ and Rust on M5 Max and Xeon Platinum 8573C. Sixteen interleaved blocks per case gave median Surface/Core runtime ratios of **0.9996 on M5 and 0.9998 on Xeon**. Xeon used the same prepared C and runtime headers as M5, with the unchanged runner implementation from `136910671`. The following 14 wire-field migrations at [58b4d6403](https://github.com/vive-code-lang/vive/tree/58b4d6403bdc4abaa0796fd2852b26ae15049cee) retained their exact checked graphs and all 36 timed C workers.

Eight workloads had a changed native worker and a first-pass interval above Core. Each repeated with 32 blocks, three seeds and both arm orders. The following ratios are normalized Surface/Core medians across the six repeats.

| Workload | M5 Max | Xeon |
| --- | ---: | ---: |
| Sparse consuming hash-map iteration | 0.9992 | |
| Reserved owning hash map | 1.0215 | |
| Reserved owning hash set | 1.0113 | |
| Interleaved B-tree append | 0.9947 | |
| B-tree set retain with removals | 1.0049 | |
| Owning heap clear | 1.0060 | |
| Wrapped word rotation phase | 1.0032 | |
| Wrapped words with head halfway | | 0.9968 |

Three M5 repeats for each reserved hash container put its interval above Core. Every interval for the B-tree retain and wrapped rotation repeat included 1. Two heap-clear repeats had lower endpoints above 1, with a third near 1.001. These are per-workload runtime measurements, separate from checker and rebuild timings. The first run's median across workloads cannot resolve individual regressions.

A map candidate unified typed-key and borrowed-byte probing in one loop. It produced ratios of 0.9903 for M5 reserved and 0.9746 for Xeon reserved but cost 1.0565 on the M5 empty case. Checking directory existence before borrowed lookup, then checking it before owned membership, did not recover every M5 lifecycle. All three variants passed their native checksum checks and stayed out of production. Complete samples include those unfavorable outcomes.

The corpus uses **594,308 / 846,883 tokens (1.4250×)**. The remaining budget difference is **170,867 tokens**. To inspect the timing samples, rejected map candidates and wire-field coverage, run `python3 scripts/artifacts.py restore logical-surface-runtime-206ecef57-20261117 --from release`.

## Direct parameter groups

At [237e804d3](https://github.com/vive-code-lang/vive/tree/237e804d3cabdb61035875ab4859f3dc6314d5bd), 3,944 logical procedure and named-signature headers use direct parameter groups, saving 6,653 tokens across 648 production modules. A mode starts a group, a type ends it, and a comma can explicitly restore ordinary retention. Names such as `edit` that also serve as mode words keep their explicit spellings where necessary. The 646 independently loadable modules reproduced their complete original declarations, including public names, generic and foreign frames, and every lowered instruction. The two transfer modules reproduced their declarations under the sequential and threaded fixture bindings.

Complete checker times for parenthesized/direct signatures were 25.67/25.76 ms for 64 helpers, 30.50/28.94 ms for 256 and 50.34/51.44 ms for 1,024. Each is a median of eight alternating M5 observations. One helper edit rebuilt one procedure in both packages and changed the linked result from 2,023 to 2,024. The no-op checked and optimized zero procedures. The edit builds took 355 and 342 ms in a single measurement per form.

Before the header migration, a checked control-flow scan identified single-use scalar copies and constants to forward. Standalone word and owner witnesses qualified 81 candidate procedures. One capacity operand changed the linked hash-policy worker on both hosts, although the isolated witness had matched. That operand kept its named place in production. All 682 roots at the named revision passed. Of the 36 complete suite workers, 33 emitted the same C as [the 117-case native run](#full-native-comparison-after-the-call-migration). The B-tree bulk, B-tree retain and planar swscale workers reproduced the full native objects on M5 and Xeon.

The complete eligible count is **587,068 Surface / 846,883 Core (1.4426×)**. Reaching 2× still requires removing **163,627 tokens**. The 16 examples use 3,798 / 7,962. Restore the whole-module, compiler, object and rebuild measurements with `python3 scripts/artifacts.py restore logical-surface-parameter-groups-20261117 --from release`.

## Conditional exits and shared decoding steps

At [254790f28](https://github.com/vive-code-lang/vive/tree/254790f28469f675152c77f3cf8bc763d13e07d9), the production corpus uses **586,195 / 846,883 tokens (1.4447×)**. Inline exits retained their lowered graphs. Two WavPack metadata procedures now publish their refusal payload at the failing guard. Their exported witnesses matched on both hosts. Six other candidates kept their original spelling because at least one host emitted a different object. Shared statements in five FFmpeg modules express packed pixel reads, FLAC decoding steps, weighted gray samples and WavPack float decomposition. All 61 declarations in those modules matched independently, including their lowered instructions.

All 682 production roots passed admission, including the two transfer modules with their providers. All 36 linked benchmark workers emitted identical C to the preceding parameter-group cohort. This extends the code-identity comparison for 117 cases. For the native timings and the two outstanding M5 reserved-container results, see the [full native comparison](#full-native-comparison-after-the-call-migration). Restore the measurements with `python3 scripts/artifacts.py restore logical-surface-wire-outcomes-20261117 --from release`.

## Named input forwarding and reserved map insertion

At [a3a9ebe41](https://github.com/vive-code-lang/vive/tree/a3a9ebe41c030c3e2ea17b1a2b1b8659c4584550), input forwarding removes 8,298 tokens from 1,501 call sites. All 3,212 declarations in the 298 changed modules reproduced the explicit calls' headers and lowered instructions. Four candidate substitutions in previously generated bodies retained their explicit operands. The production total, including the map change, is **577,909 / 846,883 (1.4654×)**. All 682 physical roots passed. The 16 samples use 3,796 / 7,962.

Eight alternating M5 checks with explicit/forwarded inputs took 32.79/32.33 ms for 64 calls, 44.26/44.44 ms for 256, and 108.23/112.26 ms for 1,024. Editing one helper rebuilt one procedure and changed the linked result from 2,023 to 2,024. The no-op rechecked and reoptimized zero procedures. Edit builds took 485 and 454 ms in one observation per spelling.

The reserved map's main lookup loop had already reproduced the Core assembly on M5. Two capacity predicates and the fault-path disposal order changed its insertion helper. The Surface source now returns as soon as capacity is sufficient, inserts directly when the table has room and explicitly drops the staged bucket if restoring its slot faults. The M5 map worker reproduces the original Core object byte for byte. Xeon emitted a different object. Four 24-block crossover runs placed reserved map runtime at 0.9993× Core on M5 and 1.0023× on Xeon. The unchanged map worker binary on M5 also showed measurable timing variation when loaded under different library arms. The owned-map iterator's four cases ranged from 0.9891× to 1.0010× on M5 and 0.9870× to 0.9949× on Xeon. The other 34 suite workers generated identical C to the preceding cohort. The allocation, fault and settlement checks passed, including 6,888 map resource histories, 72 original-key histories and 123 reference runs.

Four independent hash-set lookup candidates remain experiments. Moving empty-directory detection to the failed link load improved reserved lookup but slowed the Xeon empty case. Testing the resident prefix before hashing recovered the empty case but slowed Xeon reserved and singleton histories. Testing only the membership operation’s empty prefix improved empty lookup but also slowed Xeon reserved lookup. The current set retains its earlier timings. Restore the measurements with `python3 scripts/artifacts.py restore logical-surface-input-forwarding-20261117 --from release`.

## PAM tuple validation and header writing

A single six-row family supplies the same accepted tuple name to the P7 reader and writer. The reader checks the token extent and contents. The writer emits each literal into the destination and preserves bytes already written on refusal. The complete module went from 2,694 to 2,229 eligible Surface tokens. The [original Core program](https://github.com/vive-code-lang/vive/blob/5829dba0b02769b14998b22ce41e462879da5f14/ports/ffmpeg/pam/pam.vive) costs 3,789. At [b4ecfd374](https://github.com/vive-code-lang/vive/tree/b4ecfd374a94435f4a713891e614ee9b31350a52), the combined production total is **577,444 / 846,883 (1.4666×)**, leaving 154,003 for 2×.

The native clock used the complete public info, encode and decode procedures. Each median uses 20 alternating pairs, each with 81,920 calls across nine pixel layouts. The mixed case supplied a short view or destination every fifth call. Ratios compare the candidate to the corresponding reconstructed Core program built by the same compiler.

| Public operation | M5 complete | M5 mixed | Xeon complete | Xeon mixed |
| --- | ---: | ---: | ---: | ---: |
| Header info | 0.950 | 0.968 | 0.864 | 0.882 |
| Encode | 0.683 | 0.730 | 0.819 | 0.798 |
| Decode | 0.992 | 0.979 | 0.906 | 0.900 |

Both hosts also replayed truncation and short-capacity cases, comparing return status, published result words and the full sentinel-filled destination. The independent FFmpeg test passed 46 decoded frames, 14 encoded packets, 10 header forms, 31 malformed inputs and eight invalid encoder arguments. An indexed-table implementation retained the same accepted words but ran complete decode at 1.025× the previous Surface implementation on M5. The published family uses constant spellings at each instantiated site. Restore both experiments with `python3 scripts/artifacts.py restore logical-surface-pam-20261117 --from release`.

## Single-use subscripts

The checked procedure identifies an index's defining instruction and proves its physical place is dead after the access on both successors. A local assignment immediately before the access can then become its subscript expression. Each changed procedure was exported with concrete operands. Sixty-one procedures in 39 modules retained their direct worker C or both host objects. Eight retained their explicit local. All 682 roots passed. Among all 36 linked benchmark workers, seven changed C and produced byte-identical native objects on M5 and Xeon with their benchmark target flags. The other 29 emitted identical C.

At [df1a9929b](https://github.com/vive-code-lang/vive/tree/df1a9929b56c620b38f51044f3809fe8018478d5), this removes 560 more tokens, giving **576,884 Surface / 846,883 Core (1.4680×)**. The remaining gap is **153,443 tokens**. Restore the comparisons with `python3 scripts/artifacts.py restore logical-surface-subscript-20261117 --from release`.

## Native runtime after hash-set lookup changes

At [2e92aa1f4](https://github.com/vive-code-lang/vive/tree/2e92aa1f49e6d6f14ce4d7920c4f00a0daf5e38c), each link lookup treats a missing directory as an ordinary miss and an invalid address in an allocated directory as a fault. The growth procedure uses cold linkage, keeping reallocation and compaction off the common lookup path. The independent Rust replay passed 1,131 stock cases, 1,211 native histories, 97 Reference cases and 8,500 original-owner histories, including 15,367 physical slot transitions. The shared and packed-key replay passed 1,722 collision, identity and denial histories. Allocation and fault-order sanitizer checks passed.

Both hosts verified all four arms of all 117 cases and ran 16 interleaved blocks per case against the original Core control. Median ratios across workloads were **1.0006× on M5 and 1.0006× on Xeon**. Six subsequent 32-block crossovers gave reserved map/set ratios of **0.9967×/0.9867× on M5** and **1.0030×/0.9983× on Xeon**. All candidate correctness and allocation outcomes passed.

Two Xeon clocks needed additional investigation. Half-retained B-tree maps came in at 1.0081× across six crossovers. Moving the spare-capacity branch ahead of growth restored the original Xeon retain worker's entire linked text and read-only data. The candidate still measured slower on M5 in some rotated comparisons, so production retains the existing capacity branch. Xeon short CRC32 ran at 1.0290× despite identical linked text and read-only data. Giving the exact same libraries equal-length names in the same directory and swapping them produced 0.9995–1.0005× across six runs. The original PCM outlier of 3.73× returned to 0.9986× across six crossovers. These clock differences make the individual samples and identical-binary controls necessary when interpreting small ratios.

The full production corpus uses **576,886 / 846,883 tokens (1.4680×)**, leaving **153,445 tokens** for 2×. Two shorter Matroska CodecID readers were also exercised against seven recognized identifiers, wrong track types, and truncated inputs. The first slowed shuffled valid identifiers to 1.172× on Xeon. Grouping every name by extent slowed that workload to 1.122×. Both retain the existing production reader. Restore the fresh full results, follow-ups, and held candidates with `python3 scripts/artifacts.py restore logical-surface-native-2e92aa1f4-20261117 --from release`.

## Owning key and value projections

At [f597864ae](https://github.com/vive-code-lang/vive/tree/f597864ae69a2275cdb52fe2d466c959861981a5), each consuming map iterator owns one sequence of pairs. A key projection moves out the key and disposes of the value. A value projection reverses those roles. The B-tree and hash-map modules now declare each protocol once and instantiate both projections. All 190 B-tree and 112 hash-map declarations reproduced their original Core headers and bodies. All 36 linked workers for the 117-case runtime suite produced identical C. All 682 roots passed admission after the private-header frontend was integrated.

The consuming B-tree replay exercised 3,312 ordered native/Rust histories per container, 640 tagged drop and reserve histories per container, and 240 mandatory-resource denial and settlement histories. The hash-map replay passed 8,530 custody histories, 326 partial-drop histories, 51 Reference cases and three static refusals. The current count is **576,771 / 846,883 (1.4683×)**. Restore the comparisons with `python3 scripts/artifacts.py restore logical-surface-owning-projections-20261117 --from release`.

## B-tree traversal and WavPack record dispatch

At [4bd14ac37](https://github.com/vive-code-lang/vive/tree/4bd14ac37bb0dd609cbc48e1ffd684cd5b9a9811), the B-tree retain, split and append workers reproduced the complete original Core objects on M5 Max and the linked text and read-only data on Xeon Platinum 8573C. The earlier 1.0081× retain-half Xeon observation compared different instruction images. Recovering these images required preserving the spare-capacity comparison, the cursor's shared refusal continuation, the repack height comparison and local declaration order in the bulk transactions. The last point affects Clang's register assignment even when the checked operations agree. The fresh map and set replays each checked 957 word histories and 504 boxed histories against Rust. The split replay checked 570 histories per collection and the append replay checked 280. All nine B-tree benchmark cases passed on each host.

WavPack dispatches on the low six bits of each metadata tag. A word match whose literal arms fit in one word can reject holes with a span check and a bit mask before testing the accepted arms. Surface computes the mask from the pattern list and preserves arm order. Dynamic patterns retain their usual evaluation. Each of 12,662 native histories per host checked the success flag, seven results, both mutable buffers and 41,993 host callbacks against the original Core implementation. The histories include every six-bit tag, truncation, small buffers and refusal at each observed callback. FFmpeg 8.1.1 with the registered Vive decoder and stock FFmpeg each decoded 262,144 mono PCM bytes and 524,288 stereo PCM bytes exactly on both machines. Each also reproduced the first block independently.

Median WavPack scan time ratios use 30 randomized blocks of 57,600 complete calls per workload and host. A ratio below one favors the new dispatcher.

| Workload | M5 / Core | M5 / previous Surface | Xeon / Core | Xeon / previous Surface |
| --- | ---: | ---: | ---: | ---: |
| ordinary | 0.9561 | 0.9819 | 0.9542 | 0.9828 |
| shuffled | 0.9567 | 0.9783 | 0.8860 | 1.0049 |
| unknown | 0.9391 | 0.9554 | 0.7937 | 0.9484 |
| damaged | 0.9927 | 0.9886 | 0.9804 | 0.9988 |

The alternative linear match took 1.4287× Core time on unrecognized M5 records. A C switch alone took 1.4557×. The single-word rejection handles that case before the dispatch. The 64/256/1,024-procedure checker workload took 35.75/69.09/223.15 ms with explicit guards and 36.24/72.32/231.70 ms with the equivalent literal match. The receipt records the separate cold, no-op and one-helper edit package clocks.

Seventeen consuming transitions use their lexical refusal handler across seven modules. All seven reproduced the original checked code, slot types, occupancy and cleanup. DefraDB's three diagnostic writers reproduced their complete generated workers. The shorter table iteration candidate took 2.31× Core time in the Xeon scalar-error workload with varying destination offsets. It remains in the receipt. The SHA-1 and SHA-256 streams share block buffering. Seven public worker exports reproduced identical C and the eighth reproduced the original native object on both hosts. The raw muxer registration retained all 128 table images and all ten mutation-control headers. Across 27 further modules, 53 fixed operands now appear directly in their forwarded call frames. Forty-two word and owning specializations matched on both hosts. All 36 complete suite workers reproduced their C from the timed revision.

All 682 production modules passed admission. The ten charged helpers bring the complete production count to **575,892 / 846,883 (1.4706×)**. The full 117-case suite was timed at `8d032f524` and passed all four correctness arms on both machines. The median Surface/Core runtime ratio across workloads was 0.9993 on M5 and 0.9996 on Xeon. The six balanced runs per flagged case included a second copy of the original library. A further 32 same-path observations put the Xeon quarter-head deque at 0.9963× Core and M5 owned ASCII at 0.9876×. The M5 two- and sixteen-field ordering libraries matched byte for byte when linked with the same install name. The original library still varied by 0.4% in that control. Restore the clocks, checked histories and object comparisons with `python3 scripts/artifacts.py restore logical-surface-production-match-20261117 --from release`.
