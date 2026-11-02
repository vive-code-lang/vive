# Prepared vector operation studies

Each study prepares the input, enters the original operation, leaves it and checks the complete result. The driver also checks that the marker ran once on each arm. Flatten and splice use the original Rust clients and checked sources. Clone, extend and resize use the original Rust and C++ controls. [Flatten](../../../../../core/bench/vector-flatten/profile.py) · [Splice](../../../../../core/bench/vector-splice/profile.py) · [Clone](../../../../../core/bench/clone-from-slice/perf.py) · [Extend](../../../../../core/bench/vector-extend-within/clock.py) · [Resize](../../../../../core/bench/sequence-resize/clock.py)

| Study ID | Marked operation |
| --- | --- |
| `vectors-flatten-region` | Consume zero-, one-, three- or eight-word typed rows and read the flattened length and capacity. |
| `vectors-splice-region` | Open the splice, fold removed words, transfer the donor and finish across the original nine replacement/position modes. |
| `vectors-clone-region` | Clone an equal-length range through the cursor or borrowed interface, with word, owner reuse and owner replacement controls. |
| `vectors-extend-region` | Extend a prepared word or owning vector from its own empty, spare-capacity or relocating range. |
| `vectors-resize-region` | Resize a prepared vector or wrapped deque using a seed or generator, with spare capacity, relocation, shrinking or equal length. |
| `vectors-octet-append-region` | Append an aligned, shifted or oppositely aligned 64 KiB range to reserved and growing owning strings, then read public length and capacity. |
| `vectors-octet-search-region` | Search and split 64 KiB late/absent two-byte patterns and 8 KiB dense/overlapping patterns in the original packed and octet-backed String libraries. |
| `vectors-octet-collections-region` | Build both octet-key maps, insert, query, remove in order, write all results and drop both maps across the seven original histories. |

    ./benchmarks/bench study vectors-clone-region --check-only
    ./benchmarks/bench study vectors-extend-region --rounds 6
    ./benchmarks/bench study vectors-flatten-region --instructions

Flatten and splice reach 4,096 inputs per marked call. The bounded clone, self-extension and resize runs reach 256 residents. Their original scripts retain the larger size and link-layout sweeps. Octet append, search and the seven map histories keep their original input counts.

The default mode reports raw nanoseconds in six balanced arm orders for the vector studies and eight for the four-arm octet studies. On Linux, `--instructions` uses Valgrind and its Callgrind development header. Extend and resize preserve the historical outlined `within_work` and `resize_work` symbols, so Callgrind can toggle collection at the same worker boundary. Flatten, splice and clone use their original operation markers. `--check-only` disables both observers.

Supply `--core PATH` to choose a built issuer and `--out DIR` to retain generated programs, per-arm Callgrind files and the JSON report. On compatible x86-64 hardware, `--x86-64-v3` selects the original Clang and Rust target. Set `RUSTC` to the archived Rust 1.88 compiler when comparing its code generation. The ordinary native cases retain their full-call and refusal checks.

The octet studies reconstruct the original checked modules and stock clients from their recorded Git revisions. The loader supplies each issuer’s storage declaration separately. Append compares the OctetText prototype, public octet Utf8String, the published packed append receiver and Rust String. Search compares the two measured String representations with the original Rust and Clang++ clients. Each stock driver compares the complete output and poison suffix. The map study uses the original C caller, the matched Rust word hash and the complete emitted frame. The marked append study uses the retained `a55998169` packed receiver. The separate two-layout study uses the exact measured `73d7c7866` source and Clang++ `std::string` in both link orders. [Two-layout append](../../../../studies/stdlib/vectors/README.md) [Owning octet measurements](../../../../../core/bench/owned-octets/README.md)
