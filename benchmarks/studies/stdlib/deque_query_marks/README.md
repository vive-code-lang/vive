# One membership or projected search on a resident deque

The original checked and Clang++ callers build the same ordered IDs by pushing around a pivot, then mark one membership search or one projected lower bound. The projected key is `id >> 2`, which gives runs of four. The output contains the hit and position code, projection calls, every resident ID and a trailing guard. The five source treatments each ran 11 frames with zero, 17, 257 or 4,097 residents. All 110 original instruction counts and all five complete generated C units reproduced. [Original captures](history.json.gz) · [Source treatments](source/revisions.json.gz)

```sh
./benchmarks/bench study stdlib-deque-single-query-source-marks
./benchmarks/bench study stdlib-deque-single-query-source-marks -- --full
./benchmarks/bench study stdlib-deque-single-query-source-marks -- --shipping --full
```

The ordinary command runs membership and projected search on 257 residents. Its four marked children took 1.022 seconds on a prepared Xeon 8573C. Use `--stages deque-final-projected-cost --case 7 --roles vive` for one projected query. Separate admission controls cover a pivot beyond the resident count, zero and eight bytes of output space, and a complete 16-byte empty result with its guard. [Qualification and refusals](qualification-linux.json)

The shipping panel holds the final historical operator and changes the compiler. Both compilers accept this graph. Compiling the original caller against their standard libraries separately refuses its `project_deque_key` binding. The Clang++ control uses the original marked search, and the added Rust control uses `VecDeque`. Both issuers had identical counts on all 11 frames. At 4,097 residents, the absent membership query used 31,795 checked instructions, 28,246 Clang++ instructions and 4,161 Rust instructions. The separate 64-query rotated study has its own fixtures and counters. [All counts](measurements-linux.json.gz) · [Deque query API, #59](https://github.com/vive-code-lang/vive/issues/59) · [Resident projected searches, #258](https://github.com/vive-code-lang/vive/issues/258) · [Rotated query study](../deque_projected_search/README.md)
