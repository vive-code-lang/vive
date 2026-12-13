# Certificate coverage on a fixed Vive source tree

The 4 December reader supplied certificates for **34,154 of 34,154 concrete root occurrences** in 5,752 admitted contexts of the fixed `39d12f0573` source tree. All 34,109 concrete entries from the original compiler have certificates, including its 32,390 standalone roots. A module certificate proves a positive `sourceProgram` verdict for each local file or supplied-client entry in the compiler's coverage inventory. The generated standard library clients have both the general certificate and the operation-specific library proof for all 118 public calls. [Paired results](#paired-results-on-4-december-2026) · [Fixed sources](https://github.com/vive-code-lang/vive/tree/39d12f05736fb8f0f72e9c3e14979df4ac197fbe) · [Measured compiler](https://github.com/vive-code-lang/vive/commit/4d4aeab176086cd55b4778432d2fd0f129de41f9) · [Inventory verdict theorem](../../../proofs/lean/ViveProofs/Specification/Modules.lean)

The fifth measurement used `2c46b029e57c316f8f7d0c823491a5bb0ffe2f3a`. Its Git tree is `ee784d88f0af3f0c4262bf10b6e72f98d330a5a5`, identical to published `c84048c1b29815b146a9c0bcbca11c56223dab39` after eight commit subjects were edited. The tables label it “draft 349” and the reproduction commands use the published revision. The fourth measurement used `cdc45ea65541cee7455ca4056328bdafa362774b`.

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

The batch readers return a witness for every concrete local body in exactly the order of `./dev coverage --entries`. The inventory includes private helpers. A generic body is instantiated when selected by a concrete entry. Imported native leaves and method declarations contribute no local body. The witness for each name is exactly the result of the individual reader. If a proof fails, the batch reports the first failing entry's error after all preceding entries succeeded. [Batch contract](../../../proofs/lean/ViveProofs/Specification/Modules.lean) · [Inventory theorem](../../../proofs/lean/ViveProofs/Specification/Inventory.lean)

The table gives draft 349 results for the fixed compiler and split application sources. The input count is admitted over queried. Every admitted input in these two cohorts received a batch certificate, including 149 empty batches in each. An empty batch means the compiler identified no local concrete body. Counts overlap when an input is also compiled with a provider, as a package or with generated imports.

| Source context | Fixed `39d12f0573` | Split `aa8ae0b645` with applications |
| --- | --- | --- |
| Tracked standalone files | 5,404/6,814 inputs<br>32,394 entries (14,125 with native leaves) | 5,425/6,837 inputs<br>32,492 entries (14,111 with native leaves) |
| Default package manifest | 20/30 inputs<br>287 entries (59 with native leaves) | 22/32 inputs<br>290 entries (61 with native leaves) |
| Package with prepared dependencies | 10/10 inputs<br>48 entries (0 with native leaves) | 10/10 inputs<br>48 entries (0 with native leaves) |
| Original explicit library pairs | 227/296 inputs<br>947 entries (208 with native leaves) | 227/296 inputs<br>947 entries (208 with native leaves) |
| Additional documented bindings | 39/47 inputs<br>111 entries (12 with native leaves) | 39/47 inputs<br>111 entries (12 with native leaves) |
| Clients with staged standard modules | 46/46 inputs<br>309 entries (0 with native leaves) | 46/46 inputs<br>309 entries (0 with native leaves) |
| Explicit host layouts | 3/3 inputs<br>17 entries (0 with native leaves) | 3/3 inputs<br>17 entries (0 with native leaves) |

Both `9276a79d85` and `cdc45ea655` certified 34,109 entries in 5,748 admitted fixed contexts and 34,210 entries in 5,771 split-app contexts. Draft 349 also admits the previously rejected `outside.vive` in both populations. Its four eligible entries certify, giving 34,113 entries in 5,749 fixed contexts and 34,214 in 5,772 split-app contexts. [Source of the additional entries](https://github.com/vive-code-lang/vive/blob/39d12f05736fb8f0f72e9c3e14979df4ac197fbe/core/bench/slice-edit/rejected/outside.vive)

For explicit library clients the new reader replays admission from the captured library files, client source and logical import paths. It then selects each body from that compilation. The supplemental bindings come from recorded `--core-library` commands and metadata. The vendored clients receive tracked Surface modules under the import paths and any documented Core provider. The three host queries assume the supplied size, alignment and destructor. One Rust fixture uses its documented 64-byte, 64-aligned layout. Two `File` examples use symbolic eight-byte, eight-aligned layouts. [Snapshot reader](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/ViveProofs/Supplied.lean) · [Selectors and fixtures](../../../proofs/lean/tools/census_inputs.py)

The split cohort contains 6,456 compiler-tree, 25,455 FFmpeg and 581 DefraDB standalone entries. Three compiler-tree roots depend on the installed projects. The ordinary benchmark resolver materializes FFmpeg `08850df572c7c2339299295cc10fba5395b85401` and DefraDB `2003d646972e561ca0f04167f3d849affe341455` under `ports/`. [Pinned projects](https://github.com/vive-code-lang/vive/blob/aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c/benchmarks/inputs.py)

The historical split replay requires a Git store containing the FFmpeg object `08850df5`. The original FFmpeg repository URL returned 404 during the draft-362 study. Draft 360’s resolver can materialize FFmpeg from `b48c52d1534eb903101668aa93a3b3ebf72ef4a5:ports/ffmpeg` in the Vive repository. A fresh application cohort at that revision certifies all 32,652 standalone entries and all 34,870 root occurrences across its recorded contexts. To reproduce it, run `python3 proofs/lean/tools/census.py run current-apps.tar.xz --application ffmpeg --application defradb` from the draft-360 checkout. [Draft 360 resolver](https://github.com/vive-code-lang/vive/blob/305d989f1587d3adbd7ea896b248fa1590a96a8f/benchmarks/inputs.py)

## Individual compiler claims

The standalone columns compare the **32,390 original root identities**. The package and client columns use the 335 package and 947 original client entries, all paired. The denominator in each cell counts roots carrying that claim in that compiler. A second number after `+` counts conditional results. A dash means no root carried the claim. Each applied claim reports its assumptions or its first unsupported site in the raw result. No previously proved or conditional claim lost a positive verdict across the published comparisons.

| Claim | Standalone `aa8ae0b645` | Standalone `9276a79d85` | Standalone `cdc45ea655` | Standalone draft 349 | Packages draft 349 | Original clients draft 349 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reachable concrete instances, `instanceClosure` | 32,390/32,390 | 32,390/32,390 | 32,390/32,390 | 32,390/32,390 | 335/335 | 947/947 |
| Outcomes of retained framed bodies, `sourceFramed` | 13,621/24,483 | 24,217/24,483 | 24,483/24,483 | 24,483/24,483 | 276/276 | 237/237 |
| Resolved lexical outcomes, `sourceLexical` | 331/1,711 | 509/1,711 | 1,458/1,711 | 1,657/1,711 | 25/53 | 284/938 |
| Literal table data and lookup, `sourceTables` | — | 5,075/5,075 | 5,075/5,075 | 5,075/5,075 | — | — |
| Recorded range and table sites, `sourceTraversal` | 4,132/4,132 | 4,137/4,137 | 4,137/4,137 | 4,137/4,137 | 81/81 | 56/56 |
| Matching finite schedules, `sourceInterleaving` | 295/295 | 295/295 | 295/295 | 295/295 | 4/8 | — |
| Matching actions at the same ticks, `sourceSchedule` | 289/295 | 289/295 | 289/295 | 289/295 | 4/8 | — |
| Grant safety in the scheduler, `protocolExecution` | 203/203 | 203/203 | 203/203 | 203/203 | 8/8 | — |
| Progress under the protocol assumptions, `protocolProgress` | — | 189/203 | 189/203 | 189/203 | 8/8 | — |
| Service grants retired on ordinary return, `protocolRetirement` | 19/19 | 19/19 | 19/19 | 19/19 | — | — |
| Worker execution, `parallelExecution` | (117 + 19)/136 | (117 + 19)/136 | (117 + 19)/136 | (117 + 19)/136 | (1 + 7)/8 | — |
| Return from worker execution, `scheduledReturn` | 87/136 | 87/136 | 87/136 | 87/136 | 1/8 | — |
| Live authority for changed bytes, `byteAuthority` | (18,265 + 14,125)/32,390 | (18,265 + 14,125)/32,390 | (18,265 + 14,125)/32,390 | (18,265 + 14,125)/32,390 | (276 + 59)/335 | (739 + 208)/947 |
| Input checks in selected and lowered graphs, `valuePreflight` | 837/837 | 837/837 | 837/837 | 837/837 | 2/26 | 242/242 |
| Corresponding outcomes after optimization, `optimizedGraph` | (24,848 + 2,995)/32,390 | (27,206 + 4,201)/32,390 | (27,494 + 4,852)/32,390 | (27,499 + 4,854)/32,390 | (284 + 51)/335 | (741 + 206)/947 |
| Execution of the emitted scalar C worker, `renderedWorker` | 3,613/32,390 | 6,010/32,390 | 13,059/32,390 | 15,299/32,390 | 85/335 | 295/947 |
| Execution of the emitted public integer function, `renderedExport` | — | 781/6,708 | 1,324/6,708 | 1,605/6,708 | 36/38 | 11/25 |
| Canonical nominal result encoding, `valueResults` | — | — | — | 802/837 | 1/26 | 16/242 |
| Rendered public value function, `renderedValue` | — | — | 706/837 | 726/837 | 1/26 | 18/242 |
| Host cancellation at native boundaries, `nativeCancellation` | — | — | — | (0 + 69)/257 | (0 + 1)/60 | — |
| Worker ownership lifecycle, `ownerWorkers` | — | — | — | — | — | 428/428 |

On the 136 standalone entries with worker splits, the worker execution claim grew from **63** to **66** to **136** from the baseline through `aa8ae0b645`. The return claim grew from **85** to **87**. The execution claim covers finite prefixes, including waits. A provider must make each attempted call suspend or return a contracted outcome. Termination needs its own proof.

The first `optimizedGraph` reader covered 20,616 standalone, 98 package and 23 client entries. This claim compares completed serial Reference runs of the selected graph and the graph prepared for native lowering with the same policy and provider relation. It erases fault text and includes cases with identical instructions. The `renderedWorker` claim parses the actual C text and proves agreement of finite runs within the scalar C model. It assumes initialized inputs, valid distinct writable objects and the stated integer and compiler-builtin semantics. Interpreting and compiling the C on a real host, the ABI and machine execution remain trusted. [Native claim definitions](https://github.com/vive-code-lang/vive/blob/aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c/core/Vive/Compiler/Coverage/Native.lean)

## Subsequent claims over the same source files

Drafts 350, 351 and 352 used `d5eb97b9ad`, `84b2aaffe9` and `81052f82e1`, respectively. Each compiler certified all admitted roots in both the fixed and the pinned split-application corpora. The complete fixed counts were 34,113, 34,154 and 34,154. The corresponding split counts were 34,214, 34,255 and 34,255. Three additional files admitted in draft 351 contribute 41 local bodies. They are the counted words example and two examples importing word spans. On each compiler's own tree the standalone root counts were 6,548, 6,598 and 6,598. [Draft 350](https://github.com/vive-code-lang/vive/commit/d5eb97b9adbc921d32b40051e89307a86ccb2682) · [Draft 351](https://github.com/vive-code-lang/vive/commit/84b2aaffe96f7dabc769ac94f2672390ff8b7fa1) · [Draft 352](https://github.com/vive-code-lang/vive/commit/81052f82e17dabcd4f68b6d0b65d57dff95272e8)

Each cell counts claims issued for an entry in the fixed input tree. The first number is proved and a second number after `+` is conditional. The denominator is the number of eligible entries for that claim, including any newly admitted bodies. The paired comparison also tracks every original identity. Each earlier positive claim retained a positive verdict. The client column uses the original 296 explicitly supplied providers, with obligations on the selected native leaves.

| Claim | Standalone 350 | Standalone 351 | Standalone 352 | Original clients 352 |
| --- | ---: | ---: | ---: | ---: |
| Original lexical blocks, `sourceFramed` | 24,483/24,483 | 24,483/24,483 | 24,483/24,483 | 237/237 |
| Typed byte origins, `byteOrigins` | 7,100 + 3,434/10,534 | 7,101 + 3,434/10,535 | 7,101 + 3,434/10,535 | 109 + 3/112 |
| Ownership through local and linked workers, `ownerWorkers` | — | — | — | 428/428 |
| Graph prepared for C, `optimizedGraph` | 29,472 + 2,889/32,394 | 29,534 + 2,889/32,435 | 29,546 + 2,889/32,435 | 763 + 184/947 |
| Parsed scalar C worker, `renderedWorker` | 15,439/32,394 | 15,518/32,435 | 16,008/32,435 | 295/947 |
| Parsed public C input wrapper for host data, `renderedHost` | — | — | 105/124 | 50/57 |
| Parsed public C byte-view call, `renderedViews` | — | — | 228/6,290 | 33/54 |

For `sourceLexical`, draft 352 proves equivalence of the selected Reference computation and the lexical interpretation for 1,742/1,744 applicable standalone entries. For the 938 applicable original client entries, 422 have equivalence, 428 establish a source derivation for each Reference execution and 88 report the first unsupported site. The directional cases include recursive calls, replies and releases under declared provider contracts. Every previously proved equivalence continues to have a two-way proof. The claims expose their direction in the individual result. [Lexical claim construction](../../../core/Vive/Compiler/Correspondence.lean)

The byte-origin claim follows each live descriptor to its backing allocation under the declared initial region and host assumptions. For typed views, the physical claim relates length to bytes using the element stride. The C host and view claims check particular declarations and modeled executions of the emitted text. They assume the given ABI, representable input values, and accessible backing memory according to the declared read and write permissions. Compilation by the host toolchain and execution on hardware are separate measurements. The raw report identifies the bound theorem and assumptions on each successful entry. [Byte-origin claims](../../../core/Vive/Compiler/Coverage/ByteOrigin.lean) · [Native claims](../../../core/Vive/Compiler/Coverage/Native.lean)

## Lexical execution and native lowering in drafts 353 and 354

Both compilers certify all 34,154 concrete entries in the fixed contexts, all 34,255 in the pinned split-application contexts and all 6,598 standalone entries in their own sources. In draft 354 every applicable standalone and original supplied entry has a two-way proof of finite lexical execution. This includes the 241 clients that had a Reference-to-source implication in draft 353. Calls through a provider use the same specified replies and host effects on each side. The counts below use the original 6,814 standalone files and 296 supplied client/provider pairs. [Draft 353](https://github.com/vive-code-lang/vive/commit/741057acd581ec0970cc1dfbc786f16a0cb5df03) · [Draft 354](https://github.com/vive-code-lang/vive/commit/81102ea666cd2ebdd3ca43965374cbdb1d22ddf7)

| Claim | Standalone 353 | Standalone 354 | Original clients 353 | Original clients 354 |
| --- | ---: | ---: | ---: | ---: |
| Two-way lexical execution | 1,742/1,744 | 1,744/1,744 | 697/938 | 938/938 |
| Selected engine and optimizer | 32,411/32,435 | 32,432/32,435 | 947/947 | 947/947 |
| Word decisions folded before C emission | — | (1,993 + 68)/2,069 | — | 212/212 |
| Parsed scalar C worker | 16,130/32,435 | 17,167/32,435 | 295/947 | 371/947 |
| Parsed integer C export | 2,577/8,161 | 2,579/8,161 | 18/242 | 18/242 |
| Parsed public host call | 111/124 | 111/124 | 57/57 | 57/57 |
| Parsed public byte-view call | 1,117/6,290 | 1,122/6,290 | 33/54 | 33/54 |
| Structural key operations | — | 399/399 | — | 4/4 |
| Lexical host API | — | 986/989 | — | 29/396 |
| Lexical task parents | 26/26 | 26/26 | — | — |

The engine comparison covers completed observations from the linked and prepared graphs under typed initial arguments, the same policy and memory, and each engine's declared grants. It abstracts step counts and fault locations. Each fixed word comparison selects the planned emitted branch. Its conditional proof requires provider replies to satisfy their declared output frame and preserve the named inputs. The key reader checks mathematical operations in the retained generated workers. The lexical host reader connects finite results to `runHostObserved`, recording input requirements per entry. All 26 standalone task parents cover arbitrary initial memory, and the additional package parent is proved under its nominal input types. [Optimizer claims](../../../core/Vive/Compiler/Coverage/Selected.lean) · [Key reader](../../../proofs/lean/tools/CensusKeys.lean) · [Host and task readers](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/tools/CensusTasks.lean)

Of the previous positive claims, two byte-view results declined in draft 354. Both `qoi_header` and `qoi_info` call `qoi_be32`. The C reader split its function at the declaration after a target-clones directive. The paired archive contains the exact emitted-text diagnostic. [QOI source](https://github.com/vive-code-lang/vive/blob/39d12f05736fb8f0f72e9c3e14979df4ac197fbe/ports/ffmpeg/qoi.vive)

Draft 355 recovers both QOI results and proves the complete engine comparison for **32,435/32,435** concrete standalone roots. Word decisions cover all 2,069 applicable standalone roots, including 71 that require the stated provider assumptions. They contribute 6,090 sites on proved roots and 219 on conditional roots. The original clients contribute another 722 sites in 212 proved roots. The remaining unsupported cases are three package selections reaching `emit_digit` in the pidigits benchmark and one supplied record-filter binding. The C scalar worker reader proves 17,387/32,435 and the public byte-view reader proves 1,143/6,290. [Measured compiler](https://github.com/vive-code-lang/vive/commit/eb189069af63f3a047626a602c51eb406a6bc30f)

## Source text, worker policies and emitted C in drafts 356–359

Draft 359 proves equivalence of finite execution from captured source text and the selected Reference graph for **3,147/3,147 applicable entries** in the fixed contexts. These comprise 1,744 standalone, 938 original supplied clients, 111 bindings, 301 vendored clients, five package entries and 48 package fixtures. Each record names the lexical entry, its interpretation, the supplying provider or imported archive, the theorem and its assumptions. The same reader proves all 146 applicable entries in the generated forwarding contexts and all 65 in its own family fixtures. The manifest command reader proves the exact response to every input string for 26 public package entries and the universal preparation diagnostic for the remaining entry. The public host reader verifies all 989 eligible standalone entries and all 238 preparable original client entries for arbitrary host input. Of the 158 client entries with a universal preparation diagnostic, 146 require trusted foreign leaves and 12 require a different result ABI. [Text reader](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/tools/CensusText.lean) · [Command reader](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/tools/CensusCommands.lean) · [Host reader](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/tools/CensusTasks.lean)

| Fixed standalone claim | Draft 356 | Draft 357 | Draft 358 | Draft 359 |
| --- | ---: | ---: | ---: | ---: |
| Worker safety, proved / refuted / unresolved | 17,733 / 0 / 14,702 | 17,733 / 0 / 14,702 | 17,733 / 14,385 / 317 | 18,021 / 14,414 / 0 |
| Isolation, proved / refuted / unresolved | 17,489 / 0 / 14,946 | 17,489 / 0 / 14,946 | 17,489 / 14,629 / 317 | 17,754 / 14,681 / 0 |
| Parsed scalar C worker | 17,436/32,435 | 18,587/32,435 | 18,683/32,435 | 18,711/32,435 |
| Parsed public word export, default grants | 2,583/8,164 | 5,760/13,735 | 5,772/13,735 | 5,858/13,735 |
| Parsed public word export, conditional on required grants | — | — | 6,658/7,161 | 6,737/7,161 |
| Parsed public byte-view call | 1,170/6,290 | 1,172/6,290 | 1,180/6,290 | 1,218/6,290 |

A refuted static policy includes a feasible call path in the selected graph and the violating declaration. Draft 359 decides the remaining cases with registered methods. Among 287 fixed package roots it proves worker safety for 282 and refutes it for five, and proves isolation for 228 and refutes it for 59. The separate scheduler service query covers 136 joined-worker roots. It proves the next turn for 116, requires a provider model for 19 and exhibits an execution stranded at a receive after nine turns for one.

Draft 357 added 5,571 eligible exports returning a status alone, including 3,164 with an emitted C proof. For withheld exports, the conditional reader quantifies over grant lists containing all the reported required grants. The decision reader certifies 6,090 fixed word comparisons in 1,998 roots and 94 tag decisions in 74 roots. Its provider frame assumptions cover another 219 word comparisons in 71 roots and 26 tag decisions in 19 roots. Each decision counts a site in a selected graph.

The syntax reader checks the original text against the Surface and Core editions recorded in `compositionRevision`. With the draft-359 editions and 5,407 admitted standalone inputs, 3,766 derive directly from the Surface grammar, 502 have a composed derivation and 1,139 lack a derivation in this reader. Each composed record includes the counts by declaration form and a second result after family preparation. The draft-358 full replay required a larger process stack for the 558,023-byte `metasound_data.vive`. Draft 359 uses a tail-recursive layout reader and completed with the default stack. [Syntax reader](../../../proofs/lean/tools/CensusComposition.lean)

## Grammar, lexical semantics and generated C in drafts 360–362

Draft 361 derives the complete text of every admitted standalone file in the original corpus. The Surface grammar accepts 3,772 directly, and the composition with the Core grammar accepts 1,635. The composition reader also derives all 1,635 prepared texts, including 82 that change during family expansion. Draft 362 covers all 1,733 admitted standalone files in its own tree, including the binary16 and native assembly templates. Its two routes account for 613 and 1,120 files respectively. These counts are per document. The model of an entry’s execution is checked separately for every concrete root. [Grammar composition](../../../proofs/lean/tools/CensusComposition.lean)

All three revisions produce entry certificates for all 34,154 concrete root occurrences in the original contexts. Each also certifies three source properties for all 3,147 applicable value entries. Finite results and divergence agree with the selected Reference graph, and successful results respect their declared types. The public host result-domain claim in draft 362 covers all 1,398 applicable fixed entries. Its own source tree contains 8,838 certified root occurrences, including 6,626 standalone and 299 package entries. Its lexical claims cover all 3,604 applicable value entries, including 1,488 public entries eligible for the host result-domain theorem. The reports specify the logical and physical inputs required by each theorem and the assumptions for the supplying provider. [Text and domain readers](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/tools/CensusText.lean)

| Fixed standalone claim | Draft 360 | Draft 361 | Draft 362 |
| --- | ---: | ---: | ---: |
| Complete file grammar, direct or composed | 4,320/5,407 | 5,407/5,407 | 5,407/5,407 |
| Parsed scalar C worker | 18,735/32,435 | 18,735/32,435 | 18,788/32,435 |
| Parsed public word export, default grants | 5,866/13,735 | 5,866/13,735 | 5,883/13,735 |
| Parsed public word export, conditional on required grants | 6,756/7,161 | 6,756/7,161 | 6,783/7,161 |
| Parsed public byte-view call | 1,276/6,290 | 1,423/6,290 | 1,693/6,290 |
| Generated destruction helpers for an export | — | 474/554 | 489/554 |

Draft 362 validates the sequence of observable scheduler actions for all 303 applicable roots in the original contexts and all 304 in its own tree. The stronger tick-by-tick correspondence succeeds for 293 in each population. The original contexts include eight package roots and 295 standalone roots. Each comparison starts with the retained source workers for that concrete selection. [Scheduling reader](../../../proofs/lean/ViveProofs/Scheduling.lean)

## Paired results on 4 December 2026

The original compiler admitted 5,748 of 7,246 contexts. The final compiler admitted 5,752, adding 45 standalone entries. The two tables cover the **34,109 original concrete local entries**. The unit is a procedure in a particular input context, which fixes its files, manifest, providers and grants. Of those entries, 34,093 retain their physical name. For the 16 renamed package and fixture entries, splitting the package and module components of the encoded `mixed` symbol gives the same module, procedure, specialization and source location. The original compiler prepared the package fixtures for both measurements. [Original source and compiler](https://github.com/vive-code-lang/vive/commit/39d12f05736fb8f0f72e9c3e14979df4ac197fbe) · [Original harness](https://github.com/vive-code-lang/vive/commit/d6850246b30a569ec465cfb2888f72941d35c435) · [Final compiler and harness](https://github.com/vive-code-lang/vive/commit/4d4aeab176086cd55b4778432d2fd0f129de41f9)

| Source context | Matched entries | Combined certificates | Source program | Typing | Selected execution |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standalone files | 32,390 | 32,382 → 32,390 | 32,390 → 32,390 | 32,390 → 32,390 | 32,390 |
| Package manifests | 287 | 287 → 287 | 287 → 287 | 287 → 287 | 287 |
| Constructed manifests | 48 | 48 → 48 | 48 → 48 | 48 → 48 | 48 |
| Explicit source providers | 947 | 947 → 947 | 947 → 947 | 947 → 947 | 947 |
| Metadata bindings | 111 | 111 → 111 | 111 → 111 | 111 → 111 | 111 |
| Vendored module trees | 309 | 306 → 309 | 306 → 309 | 309 → 309 | 309 |
| Host grants | 17 | 17 → 17 | 17 → 17 | 17 → 17 | 17 |
| All matched occurrences | 34,109 | 34,098 → 34,109 | 34,106 → 34,109 | 34,109 → 34,109 | 34,109 |

The combined certificate links source expansion, selection, typing and resource behavior. The original client reader started at the admitted graph. The final reader replays the importing source and its supplied provider. The proof assumes the behavior and resource contract of native leaves on 14,404 matched entries. Storage uses an ordinary frame on 34,101 entries, an initially closed pool on 5 and shared reservations on 3. [Certificate and storage hypotheses](../../../proofs/lean/ViveProofs/Specification.lean)

The typing counts record successful decisions by the independent checker. The compiler law also proves that *every* local body in a successful selection from lexically compiled modules is well typed and that the checker accepts it. It covers captured files, host grant binding and supplied Surface clients where configuration preserves the procedure declarations. Selected execution compares the original linked and prepared engines on typed inputs, including return or refusal, output slots, faults and final memory. The comparison uses the stated scheduler options, a common policy and initial memory, and abstracts instruction counts and fault location text. Both call preflights accept for 34,038 entries. The other 71 give a preflight diagnostic. [Compiler law](../../../proofs/lean/ViveProofs/Typing/Producer/Configurations.lean) · [Supplied clients](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/ViveProofs/Typing/Producer/Snapshots.lean) · [Execution comparison](../../../core/Vive/Compiler/Coverage/Selected.lean)

Among the original entries, `sourceText` and `sourceDivergence` each certify 3,114 authored value bodies. `sourceFramed` certifies 25,262 retained framed bodies. The termination reader proves normalization for 2,965 of the 3,114 value bodies under their stated input and provider contracts. A further 148 require representation invariants. It proves divergence for `scalars.vive` entry `stall` on input `[10]`. The expression-order reader `sourceEvaluation` proves 26,750 of the 34,109 original entries, up from 26,748. The applicability of each source reader depends on what lexical evidence the compiler retained. [Source readers](../../../proofs/lean/tools/README.md)

The C columns count complete correspondence claims over entries with that verdict. The reader checks a model of the parsed emitted C. A granted export assumes a permission list containing its required grants. Default exports use the compiler’s ordinary permissions. ABI-specific columns can overlap. Clang, machine execution and external services remain trusted components. The C worker reader has 14,781 outstanding cases. Of 8,109 unsupported default exports, 6,837 have a conditional proof under explicit permissions. [Native claims](../../../core/design/checked-declarations.md#check-proof-coverage)

| Source context | C worker | Default C export | Granted C export | C byte views | C value export | C host inputs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Standalone files | 18,800/32,390 | 5,898/13,735 | 6,785/7,161 | 2,607/6,290 | 812/837 | 114/124 |
| Package manifests | 38/287 | 16/35 | 0/13 | 9/14 | 0/2 | — |
| Constructed manifests | 48/48 | 24/24 | — | — | 2/24 | — |
| Explicit source providers | 371/947 | 30/242 | 47/143 | 33/54 | 21/242 | 57/57 |
| Metadata bindings | 51/111 | 38/46 | 5/6 | 11/13 | 37/46 | — |
| Vendored module trees | 20/309 | 9/41 | — | 28/30 | 8/41 | — |
| Host grants | 0/17 | 3/4 | — | — | — | — |
| All matched occurrences | 19,328/34,109 | 6,018/14,127 | 6,837/7,323 | 2,688/6,401 | 880/1,192 | 171/181 |

## Public standard library calls

The declaration reader constructed one client from each Surface standard module, with a call for every public function it parsed. The table uses the original `39d12f0573` sources. Each run staged the captured module under its declared import path. The seven explicit providers supply checked Vive code, and the selected graphs here have no native leaves. In `std.order` the numeric binder is a public domain spanning all unsigned 64-bit words. The `std.deque` consumers of `iter` and `range` observe the length of the iterator in its successful match arm, keeping the parent borrowed. The other declarations forward their results. [Client generator and declaration theorem](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/proofs/lean/ViveProofs/Libraries/Forwarding.lean) · [Published provider mapping](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/README.md#choose-a-module-and-provider)

The original query and drafts 349 through 354 certified all 118 public operations and 28 local helpers under these recipes. The original reader starts from the admitted graph for an explicit provider. Draft 349 replays admission from the captured client and library. The six rightmost columns count public calls carrying a proved `librarySemantics` claim about the operation in the selected graph. Its applicability is specific to the library proof. The full archive also reports claims for helper bodies.

| Module | Provider under `core/std/` | Public calls certified | All local bodies certified | 349 | 350 | 351 | 352 | 353 | 354 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `be` | Self-contained | 2 | 4 | 0 | 0 | 0 | 2 | 2 | 2 |
| `bytes` | `byte_order.vive` | 4 | 8 | 2 | 2 | 2 | 2 | 2 | 4 |
| `deque` | `deque_into_iter.vive` | 38 | 39 | 20 | 29 | 38 | 38 | 38 | 38 |
| `hashmap` | `owned_hash_map.vive` | 23 | 24 | 23 | 23 | 23 | 23 | 23 | 23 |
| `hashset` | `owned_hash_set.vive` | 10 | 10 | 0 | 0 | 0 | 0 | 8 | 10 |
| `le` | Self-contained | 2 | 4 | 0 | 0 | 0 | 2 | 2 | 2 |
| `order` | Self-contained | 5 | 10 | 0 | 0 | 5 | 5 | 5 | 5 |
| `search` | `search.vive` | 4 | 8 | 4 | 4 | 4 | 4 | 4 | 4 |
| `utf8` | `utf8.vive` | 2 | 4 | 0 | 0 | 0 | 0 | 2 | 2 |
| `vector` | `vector_transfer.vive` | 25 | 29 | 25 | 25 | 25 | 25 | 25 | 25 |
| `words` | Self-contained | 3 | 6 | 0 | 0 | 0 | 3 | 3 | 3 |
| **Total** | | **118** | **146** | **74** | **83** | **97** | **104** | **114** | **118** |

## Additional supplied and staged sources

A separate trial treated every admitted provider file as a possible library for a Surface source lacking an admitted file-based context in the draft-349 complete archive. The source revision was `39d12f0573`. The discovery reader at `a3e189c614` received 1,106 such source paths. It captured 463 client graphs and tried them against all 5,403 admissible libraries among the 6,814 tracked files, for 2,501,589 binding attempts. A successful bind specifies one possible environment for the source. Each pairing carries its own declarations and foreign-call assumptions. [Selector](../../../proofs/lean/tools/census_providers.py)

The binder admitted 17,042 combinations on 338 additional client paths. Of those paths, 328 have a local body under some provider. There are 1,264 distinct client-path and procedure-name pairs and 33,720 concrete occurrences across providers, including 4,624 with native leaves. Both the discovery compiler and draft 351 certified all 33,720 occurrences and 17,042 modules, including 1,965 empty modules. Draft 351 also proved all 27,635 applicable `ownerWorkers` and 24,800 `ownerLifecycle` claims. The other 125 captured clients have no admissible provider in this set. The 643 remaining inputs failed client capture, which requires a valid Surface graph and its imports. The archive includes the individual capture and binding diagnostics.

For test layouts recorded in case metadata, a separate query reconstructs each logical pathname from its tracked file. The scope also includes two resource bridge variants, the public outcome driver and a three-module counted collection client. Draft 352 admitted 39/40 layouts and certified 256/256 entries, including 25 with native leaves. The remaining layout is the foreign nominal rejection fixture. Both the recorded layout and any required provider are in each query. Imported modules can also be selected directly with the original provider using `--imports`. These contexts overlap the standalone and provider populations. [Layout selector](../../../proofs/lean/tools/census_inputs.py)

## Distinct files across admission contexts

The original tree contains **6,814 tracked Vive files**. With the draft-352 compiler, **6,090** have an admitted context in the combined search below, and **5,935** have at least one certified local runtime entry. Files can contribute several procedures and appear under multiple hosts and providers. Each row counts a file once across the cumulative set of queries. Package members use their declared source location under the manifest directory. A prepared package fixture uses the source named by its recipe. The generated public library calls have their own inventory above.

| Cumulative contexts | Files with admission | Files with a certified local entry |
| --- | ---: | ---: |
| Standalone file | 5,407 | 5,265 |
| Documented providers, host grants, family configurations and reconstructed module layouts | 5,771 | 5,626 |
| Package manifests and prepared fixtures | 5,803 | 5,658 |
| Imported files promoted to entry modules with their provider | 5,866 | 5,715 |
| Alternate explicit provider trials | 6,090 | 5,935 |

For this trial, 1,043 files lacked an admitted context after the second row. Of these, 408 could supply a captured Surface graph. The compiler tried all 5,407 admitted providers against each of those graphs and admitted 15,462 combinations from 287 source paths. The additional contexts in the third and fourth rows include some of those paths. Among the final 724 unavailable files, 607 failed graph capture and 117 had a captured graph with zero accepted providers. The 155 files with admission and zero eligible local entries include declarations and generic workers. Their per-file inventories identify the applicable forms. [Cumulative path reader](../../../proofs/lean/tools/census_report.py) · [Selector and search inputs](../../../proofs/lean/tools/README.md)

All 29,582 concrete root occurrences from the alternate bindings have the combined certificate. Repeating them at `41020ad128` yielded 27,746 lexical equivalences, 367 Reference-to-source implications and 1,089 unsupported cases among the 29,202 applicable occurrences. At draft 355, all **29,202/29,202** applicable occurrences have a lexical equivalence proof. The binding pairs supply explicit declarations and each proof carries the assumptions associated with its chosen provider. [Measured compiler](https://github.com/vive-code-lang/vive/commit/41020ad128)

## Which inputs contributed entries?

Each reader used the source and standard library from the same Git revision. We paired every concrete local body, including private helpers, by context, path, optional provider and procedure. A procedure can occur in multiple contexts. All 7,150 input contexts had the same admission status and root names across the three readers.

- **Standalone** covered 6,814 tracked `.vive` files. The ordinary loader admitted 5,403, including 142 without a local concrete body. The other 1,411 include rejection fixtures and files requiring a library, package or generated imports. Typing succeeded for 5,366 admitted inputs and reported 37 without bodies. The 5,261 inputs with concrete bodies yielded 32,390 roots. The independent CLI inventory matched all 500,256 baseline claim statuses and first unsupported reasons.
- **Packages** covered every tracked `vive.toml`. Of the 30 manifests, 20 loaded directly, and 16 of these contributed 287 entries. The other ten needed the private numeric sources and packed dependencies generated by their tests. They contributed 48 entries. All subsequent readers reused these bytes. `Specification.certifyPackage` received the linked images and retained sources from the package loader. [Fixture recipes](../../../proofs/lean/tools/census_inputs.py)
- **Clients** used all 296 source/provider pairs from the original test metadata. The `--core-library` loader admitted 227, including two without entries. The query at `aa8ae0b645` used `Surface.select` and `Specification.check` on this admitted graph and catalog. The archive identifies the 69 unavailable pairs and their diagnostics. [Original cohort](../2026-12-02-formal/README.md#coverage)

The independent grammar reader found a derivation of `program` for 392/392 value modules, 20/22 mixed modules and 2,243/3,398 logical files containing only retained Surface bodies. Another 413 logical files combined retained and physical Core bodies, and each lacked a Surface grammar derivation. The remaining 1,178 logical inputs comprised 1,132 with only physical Core bodies and 46 with no bodies. All 227 admitted explicit clients had a derivation. Grammar recognition, typed admission and execution each have their own verdict. [Grammar probe](../../../proofs/lean/tools/CensusGrammar.lean)

At draft 349, 4,226 of the admitted standalone sources in the fixed tree received a grammar query. Reading both EBNF editions with the same recognizer recovers an additional 54 logical files and one mixed file using the current syntax. Recognition with the current rules yields **392/392 value**, **21/22 mixed** and **2,297/3,398 logical** files with exclusively retained bodies. The 414 logical files combining retained and physical Core bodies each lack a derivation under either edition. Physical Core files without retained bodies are counted separately. The fourth reader lost 34 historical nested-angle derivations after a grammar role was renamed. Draft 349 detects the structural angle pair and recovers every historical derivation. [Recognizer](../../../proofs/lean/ViveProofs/Grammar.lean) · [Draft grammar](https://github.com/vive-code-lang/vive/blob/c84048c1b29815b146a9c0bcbca11c56223dab39/surface/spec/grammar.ebnf)

The corpus at `aa8ae0b645` itself contains 3,103 tracked files following the application split. Of these, 1,713 admit and 1,601 have local runtime bodies. The reader certifies all 6,449 standalone roots, 338 package roots and 947 original client roots in this tree. This run uses the newer sources and package producer.

The `9276a79d85` checkout itself yields **6,506/6,507** standalone entries, **340/340** package entries and **947/947** original explicit library entries. The new unsupported `edit_entry` calls `map_edit`, whose lexical `edit.call hm_edit cells pos state args` needs projection through the generated worker before the source-program query can certify it. The archive retains the exact error and path. [Source fixture](https://github.com/vive-code-lang/vive/blob/9276a79d856e7a5198efba3fe9c7e44da344cb9c/core/tests/integration/objects/storage.vive)

With the sparse edit projection repair applied to that compiler, the same source inventory gives **6,507/6,507** standalone certificates. Only the verdicts for `edit_entry` changed. Its `sourceProgram` and `sourceSafety` claims are proved, and `sourceFramed` becomes applicable with an unsupported result in that revision. To replay the isolated repair, apply the linked commit to the third compiler and repeat its own census. [Projection repair](https://github.com/vive-code-lang/vive/commit/035123a7810f88ab2e1281b5ef8c464bf0dd50b6)

The `cdc45ea655` source tree contributes **6,518/6,518** standalone entries. Draft 349 has **6,545/6,545** standalone entries and the independent framed claim holds for all 2,195 applicable standalone roots and 284 package roots. The current and archived application sources have separate provider and import bindings.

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

Replay the fourth and fifth readers on those same inputs. The last two commands use the declaration-derived client selector to generate the public calls and replay them with the published reader. The already generated source and declaration inventory are included in the archive.

```sh
git worktree add --detach "$study/fourth" cdc45ea65541cee7455ca4056328bdafa362774b
git worktree add --detach "$study/fifth" c84048c1b29815b146a9c0bcbca11c56223dab39
git worktree add --detach "$study/generator" ac8c465392b4670bbbaec341171021f42db08fc1
for rev in fourth fifth; do
  tool="$study/$rev/proofs/lean/tools/census.py"
  for cohort in base complete apps; do
    python3 "$tool" run "$study/$rev-$cohort.tar.xz" --repeat "$study/$cohort.tar.xz"
  done
  python3 "$tool" run "$study/$rev-own.tar.xz"
done
tool="$study/generator/proofs/lean/tools/census.py"
python3 "$tool" run "$study/public-calls.tar.xz" --compiler "$study/base" --kind forwarding
python3 "$tool" run "$study/draft349-public.tar.xz" --compiler "$study/fifth" --repeat "$study/public-calls.tar.xz"
```

Replay the independent syntax comparison with the same draft-349 compiler and archived files, selecting its published grammar for the second run. The grammar field in each file row records the profile, presence of raw Core and recognition verdict.

```sh
git worktree add --detach "$study/editions" a3e189c6144b5daef258ae6eb6c0d124f46b95e8
tool="$study/editions/proofs/lean/tools/census.py"
python3 "$tool" run "$study/new-grammar.tar.xz" --compiler "$study/fifth" --repeat "$study/base.tar.xz" --grammar-revision c84048c1b29815b146a9c0bcbca11c56223dab39
python3 "$tool" compare "$study/fifth-base.tar.xz" "$study/new-grammar.tar.xz" > "$study/grammar-change.json"
```

Reproduce the later paired measurements with the same source and fixture archives in the shell above. Each revision can use its own runner. The trial selector records the eligible provider inventory and each binding result in `fixture/discovery/`. A repeat preserves the resulting combinations.

```sh
git worktree add --detach "$study/350" d5eb97b9adbc921d32b40051e89307a86ccb2682
git worktree add --detach "$study/351" 84b2aaffe96f7dabc769ac94f2672390ff8b7fa1
git worktree add --detach "$study/352" 81052f82e17dabcd4f68b6d0b65d57dff95272e8
git worktree add --detach "$study/353" 741057acd581ec0970cc1dfbc786f16a0cb5df03
git worktree add --detach "$study/354" 81102ea666cd2ebdd3ca43965374cbdb1d22ddf7
git worktree add --detach "$study/355" eb189069af63f3a047626a602c51eb406a6bc30f
git worktree add --detach "$study/356" feddad05549bd83ef1b395d41ae4549bd740ec56
git worktree add --detach "$study/357" 53e04fa78b96d276979fd5c94e9db7490730ad55
git worktree add --detach "$study/358" f9c4afbe2a128b23834fe0bfb3db399ec65e84e2
git worktree add --detach "$study/359" 2825dae63d009531f78f301b25ef025e06d86c53
git worktree add --detach "$study/360" 305d989f1587d3adbd7ea896b248fa1590a96a8f
git worktree add --detach "$study/361" 95d3034a7361438e993700fecab73a82628511b7
git worktree add --detach "$study/362" b872901fcf16e21243394ad48da7e948b1bf63ba
for rev in 350 351 352 353 354 355 356 357 358 359 360 361 362; do
  tool="$study/$rev/proofs/lean/tools/census.py"
  for cohort in base complete apps public-calls; do
    (if [ "$rev" = 358 ]; then ulimit -s unlimited; fi
     python3 "$tool" run "$study/$rev-$cohort.tar.xz" --repeat "$study/$cohort.tar.xz")
  done
  python3 "$tool" run "$study/$rev-own.tar.xz"
done
python3 "$study/editions/proofs/lean/tools/census.py" run "$study/trial.tar.xz" --discover "$study/fifth-complete.tar.xz"
python3 "$study/351/proofs/lean/tools/census.py" run "$study/351-trial.tar.xz" --repeat "$study/trial.tar.xz"
git worktree add --detach "$study/layouts" 7e833d305fab6aa5da45e4a1cff671406bae02d1
python3 "$study/layouts/proofs/lean/tools/census.py" run "$study/staged.tar.xz" --compiler "$study/352" --source-revision 39d12f0573 --kind staged
```

The distinct-path query uses the original complete package fixtures in addition to all literal file contexts. From this guide’s checkout, run the following after the commands above. The final JSON lists each file whose captured contexts lack an admission, an eligible root or a certificate. The trial archive also retains the original capture results in `fixture/discovery/captures.json`.

```sh
git worktree add --detach "$study/contexts" 703dc73d6ebc936a11d66a49fb47ae12cb32fd46
git worktree add --detach "$study/lexical" 41020ad128
tool="$study/contexts/proofs/lean/tools/census.py"
python3 "$tool" run "$study/literal.tar.xz" --compiler "$study/352" --source-revision 39d12f0573 \
  --kind file --kind client --kind host --kind binding --kind family --kind staged --kind vendored
python3 "$tool" run "$study/imports.tar.xz" --compiler "$study/352" --imports "$study/literal.tar.xz"
python3 "$tool" run "$study/pairs.tar.xz" --compiler "$study/352" --discover "$study/literal.tar.xz"
python3 proofs/lean/tools/census.py paths "$study/literal.tar.xz" "$study/352-complete.tar.xz" \
  "$study/imports.tar.xz" "$study/pairs.tar.xz"
python3 "$study/lexical/proofs/lean/tools/census.py" run "$study/lexical-pairs.tar.xz" --repeat "$study/pairs.tar.xz"
python3 "$study/355/proofs/lean/tools/census.py" run "$study/355-pairs.tar.xz" --repeat "$study/pairs.tar.xz"
```

To reproduce the 4 December comparison, reuse the base and complete archives from the shell above. The first invocation repeats the original standalone, package, fixture and provider queries. The second adds metadata bindings, vendored trees and host grants. The equivalent combined invocation produces one archive for `compare`. Its `pairedClaims.file` counts cover the 32,390 unchanged standalone symbols. For each other context the two `summary.json` inventories cover the same local entries, including the 16 renamed symbols.

```sh
git worktree add --detach "$study/final" 4d4aeab176086cd55b4778432d2fd0f129de41f9
tool="$study/final/proofs/lean/tools/census.py"
python3 "$tool" run "$study/final.tar.xz" --repeat "$study/base.tar.xz"
python3 "$tool" run "$study/final-supp.tar.xz" --repeat "$study/complete.tar.xz" --kind binding --kind vendored --kind host
python3 "$tool" run "$study/final-complete.tar.xz" --repeat "$study/complete.tar.xz"
python3 "$tool" compare "$study/complete.tar.xz" "$study/final-complete.tar.xz" > "$study/final-change.json"
```
