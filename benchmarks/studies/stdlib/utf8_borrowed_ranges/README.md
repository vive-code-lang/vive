# Borrowed and owning UTF-8 range queries

The elapsed study times one complete request on 65,536 prepared bytes. The provider validates the bytes, executes 64 or 4,096 range and checked-split queries, and returns a digest of every result. It compares a borrowed Vive view with an owning Vive string, Rust `str` and Clang++/ICU. Each program runs at two link placements separated by 32 bytes. Input allocation and filling precede the clock. The measured batch includes every provider call and the sum of its returned digests.

The two instruction studies profile borrowed and owning inputs separately. They measure `vive_ranges`, then the `range_loop` call inside it on the same input. Each isolated loop count must match the cost of that call in the enclosing profile. ASCII input is filled with `a`. Mixed input repeats the eight UTF-8 bytes for `aé猫xZ`. The complete studies also cover a 64-byte input. [Original borrowed source](../../../../core/bench/utf8-borrow/ranges.vive) · [Original owning source and independent controls](../../../../core/bench/utf8-view)

Run these commands from the repository root on x86-64 Linux with Lean 4.19.0, Clang and Clang++ 18, Rust 1.88.0, Valgrind and ICU 74.2 development headers. Keep the three source revisions named in `prepare.py` available in Git. The first run builds the selected issuers and programs.

```sh
export VIVE_UTF8_RANGE_CACHE=/tmp/vive-utf8-ranges
./benchmarks/bench study stdlib-utf8-borrowed-range-clocks
./benchmarks/bench study stdlib-utf8-borrowed-range-instructions
./benchmarks/bench study stdlib-utf8-owned-range-instructions
./benchmarks/bench study stdlib-utf8-borrowed-range-clocks --regrade-only
./benchmarks/bench study stdlib-utf8-borrowed-range-instructions --shape mixed --rounds 4096 --out /tmp/utf8-mixed
./benchmarks/bench study stdlib-utf8-owned-range-instructions --all --out /tmp/utf8-owned
```

The clock default runs 24 short pairs across six ASCII/64 cells. For the original physical schedule, pass `--all --original-order --cpu N --sibling M --min-cpu-wall 0.98 --out /tmp/utf8-clocks.json` using an idle physical core and its parked SMT sibling. This reuses all original child batch sizes and the 192 admitted block orders. The original tape also retains 40 rejected pairs and the calibration children. `--all --archived-batches --blocks 4 --seed 716493` selects an independent balanced order. The quick default took 0.17 s on a Xeon Platinum 8573C with cached products, the physical replay took 43.88 s, and the two default counter runs took 1.51 s each. Building both issuers from public Git took 125.81 s with separate eight-CPU assignments. Building the controls and both link placements then took 2.48 s. [Qualification and per-cell timings](qualification.json)

On 65,536 ASCII bytes and 64 queries, borrowed Vive took 1.56–1.81× Rust time across two fresh schedules and both placements. The query loop used 3,274 instructions versus Rust’s 3,660. The rest of the request used 59,460 versus 28,741, including the one-time UTF-8 validation. With 4,096 ASCII queries Vive took 0.84–0.86× Rust time. On mixed input and 4,096 queries, changing the placement moved the ratio from 0.77× to 1.10–1.12× in both schedules. These results reproduce the historical issuer and provider source pairs. [Borrowed UTF-8 issue #134](https://github.com/vive-code-lang/vive/issues/134) · [Linked placement issue #136](https://github.com/vive-code-lang/vive/issues/136)
