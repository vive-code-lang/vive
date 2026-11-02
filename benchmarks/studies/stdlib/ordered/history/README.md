# Ordered-tree source comparisons

These clocks run the original Core and Rust callers for set-algebra size hints, map/set clear and owned set-key replacement. Each process constructs its trees, executes the selected operation, returns or observes every required resident and destroys the trees. The process prints a checked result and the elapsed nanoseconds inside that interval. The clock driver and kernel are linked in both original object orders.

Run a prepared case on Linux x86-64-v3 with Lean 4.19.0, Clang 18 and Rust 1.88.0. The public checkout needs the historical Git objects. Set the compiler arguments when the tools are outside the normal PATH.

```sh
./benchmarks/bench study stdlib-ordered-size-hint-source-clocks -- --cpu 6 --sibling 7
./benchmarks/bench study stdlib-ordered-clear-source-clocks -- --comparison matched --output /tmp/clear.json
./benchmarks/bench study stdlib-ordered-replace-source-clocks -- --all --check-only
```

The default selects 4,096-element inputs. Use `--all` for the original 4,096- and 65,536-element cases. `--comparison historical` builds the original checked source policies and stock Rust. `--comparison matched` compiles the same accepted library operation with pre-unification `b5df8260c` and post-unification `c6014b6e7` and compares it with Rust and Clang++. `--comparison both` retains both sets of roles. Supply `--sdk before=/path/to/core --sdk after=/path/to/core` to reuse prepared compilers. The default cache is `.research-cache/benchmarks/ordered-history`.

| Family | Original source and roles | Recorded child processes | Admitted / attempted groups |
| --- | --- | ---: | ---: |
| Tagged set scans and hints | `e3d87918` prior, `5cb5dd54` library count, `0855be5f` nested count, Rust | 2,990 | 512 / 716 |
| Clear and refill | `05b10261f` retaining clear, fresh tree, Rust clear and fresh tree | 2,980 | 384 / 649 |
| Release and reuse | `a20978bc` releasing clear, explicit reuse, fresh tree, Rust clear | 2,428 | 384 / 511 |
| Replace an equal key | `2bfa09a4` direct and remove-then-insert, each in Vive and Rust | 864 | 160 / 176 |
| Integrated clear helper | `bd0755a4` clear, fresh, reuse and Rust clear | 52 | 8 / 11 |
| Integrated replace helper | `bd0755a4` direct and composed in Vive and Rust | 44 | 8 / 9 |

The set-algebra grid has seven scan modes and twelve query modes. Both trees hold keys with separately owned payloads. A scan keeps its first returned resident alive until after the iterator closes. Query callers fold the finite lower and upper bounds when they open the iterator, and selected modes repeat the observation after each yielded resident. The nested representation needed a three-file checker extension at `0855be5f`. Its own original issuer runs that trial. The frozen compiler comparison uses the library-only outer representation. The Clang++ adapter maintains the same counts, endpoint behavior, side selection and skewed search over `std::set`.

Clear workloads alternate low and high insertions. They include fragmented removal and insertion, zero to four clears, and empty, partial and full refill. Map values own two words. A separate allocation run checks every expected 16-byte payload allocation and balanced frees. The ordinary Rust and C++ APIs provide clear and reconstruction. The explicit capacity-reuse role is a Vive operation.

Replacement compares keys by rank and owns a separate payload. The digest grades every old rank and payload returned by a hit, the missing result on a miss, and every remaining owner in ascending rank order. Clang++ exchanges payload ownership on a direct hit and erases and reinserts on the composed path. All release and allocation-audit programs use the original drivers.

`--history` regrades all 9,358 saved children, including pilots and rejected groups, and the original group admissions. `--original-order --all --cpu CPU --sibling SIBLING` reruns the admitted historical order and repetition counts. `--batch-divisor N` scales those repeats for a shorter diagnostic. Original groups required each child to return the expected digest, reach 98% CPU-to-wall time and observe zero sibling activity. The quick clock targets 4 ms per child and admits at 90% CPU-to-wall. When a sibling is supplied, its counter must stay quiet. Set `--blocks`, `--target-ms` and `--min-cpu-wall` for a longer comparison. The report keeps link placements and all attempted groups separate.

The saved tapes reproduce all 1,008 published ratio, median and quartile rows. The [qualification](qualification.json) records the cold source builds and complete release and ownership checks. The [paired measurements](matched.json.gz) give both frozen compilers and the independent Clang++ and Rust arms for every case, placement and seed. All nine pre/post provider objects and all 18 linked programs were byte-identical. The skewed 4,096-key set-difference caller took 2.10–2.16 times the Rust time. Four full refill rounds on 65,536 keys took 2.21–2.29 times the Rust time. Both intervals include tree construction and destruction. [Set iteration issue](https://github.com/vive-code-lang/vive/issues/150) · [Ordered ownership issue](https://github.com/vive-code-lang/vive/issues/151)

Strict historical admission can reject very short children after scaling their repeat counts. The runner reports the last CPU and sibling observations after 32 failed attempts. Use the original repetitions for that case or adjust the batch size or quick-clock target explicitly.
