# Dense hash policy results

Pre- and post-unification Vive executed exactly the same number of guest instructions on all eight histories. The three original instruction tables and the dense-library qualification reproduce from source. These counts bracket one complete history on a Xeon Platinum 8573C with Clang 18.1.3, Rust 1.88, Boost 1.83 and Valgrind 3.22. [Machine-readable observations](qualification.json.gz)

| Keys and constructor | Before = after | Rust | GNU node | Boost flat |
| --- | ---: | ---: | ---: | ---: |
| Map, 4,096 rotating, lazy | 4,207,475 | 4,490,280 | 7,385,939 | 4,556,862 |
| Map, 4,096 rotating, reserved | 4,085,782 | 3,894,722 | 7,003,328 | 3,984,490 |
| Map, 256 colliding, lazy | 1,445,856 | 1,612,415 | 501,449 | 1,182,601 |
| Map, 256 colliding, reserved | 1,435,337 | 1,386,320 | 435,656 | 1,074,932 |
| Set, 4,096 rotating, lazy | 2,324,285 | 2,373,434 | 4,907,867 | 2,043,436 |
| Set, 4,096 rotating, reserved | 2,095,121 | 1,781,063 | 4,435,244 | 1,535,108 |
| Set, 256 colliding, lazy | 1,110,142 | 1,519,474 | 342,375 | 899,902 |
| Set, 256 colliding, reserved | 1,099,433 | 1,326,260 | 309,793 | 811,685 |

The initial, capacity and Clang cohorts each reproduced their 20, 16 and 24 original counts from freshly built programs. Repeating the recovered original executables also reproduced all 60 counts. The earlier/dense qualification reproduced its 32 recorded role/shape counts. Its earlier Vive column uses the same earlier library workload as the capacity table. The frozen comparison uses the dense e69aebe3 library on 3b8caf05, b5df8260 and c6014b6e. The two frozen compilers took 51 more instructions per history than 3b8caf05 on these inputs. The original 384-process dense timing study is preserved separately with its medians and paired ratios. [Original measurements](original.json)

## Where the reserved collision set spends instructions

The set receives each new key twice. Vive's successful insertion usually links the new cell at the tail found by `policy_find`, so the immediate duplicate probes the chain again. GNU's node table puts the new key at the head. After the workload's explicit reserve, both tables can drain the original checked fixture in key order.

The diagnostic counts real equality comparisons separately during insertion, reserve, and lookup/extraction. A second executable measures guest instructions without the counters. Its four checked insertion/rehash combinations keep the original keys, hash salt, values and final digest. The two additional C controls remove the directory bound and live-slot check only inside the selected `policy_find` body, on these valid histories. All eight providers passed the original 672 ordinary inputs.

| 256 colliding set keys, reserved | Fill comparisons | Lookup/extract comparisons | Guest instructions |
| --- | ---: | ---: | ---: |
| Original insertion and rehash | 65,536 | 512 | 1,099,433 |
| Reverse order at rehash | 65,536 | 65,792 | 2,078,886 |
| Prepend new entries | 32,896 | 65,792 | 1,556,905 |
| Prepend and reverse at rehash | 32,896 | 512 | 577,958 |
| Original order, skip the two traversal checks | 65,536 | 512 | 707,758 |
| Prepend and reverse, skip the two traversal checks | 32,896 | 512 | 348,457 |
| GNU standard node set | 32,896 | 512 | 309,793 |
| Boost flat set | 65,536 | 23,462 | 811,685 |

The matching-order checked set used 47.4% fewer instructions than the original set. The two traversal guards accounted for another 229,501 instructions in that comparison. The analogous reserved map moved from 1,435,337 to 814,914 to 481,601 instructions, versus GNU's 435,656. A production change would need to preserve the required ordering and establish that a directory link addresses a live cell before eliding either check. The final finite controls still used 12.5% more instructions than GNU for the set and 10.5% more for the map. [Policy table source](https://github.com/vive-code-lang/vive/blob/e69aebe32334e9d49e91baeb85ac93f337f751c1/core/std/hash_policy.vive#L89-L281) [Collision-chain order #240](https://github.com/vive-code-lang/vive/issues/240) [Checked directory bounds and slot liveness #241](https://github.com/vive-code-lang/vive/issues/241)

On the reserved rotating set, both interventions together changed the count from 2,095,121 to 2,063,966, compared with Rust's 1,781,063 and Boost's 1,535,108. The collision diagnosis explains little of this different workload. Its hash, table construction and lookup costs remain part of the existing operation-level investigation. [Hash performance issue #127](https://github.com/vive-code-lang/vive/issues/127)
