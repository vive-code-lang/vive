# Extending a vector from its own range

`vector_extend_from_within` reserves space and opens a checked edit for an original half-open range. Each source is a read-only borrow from that edit. Release the borrow before putting a clone into the tail. Finishing succeeds after the entire original range was copied. If cloning stops early, `vector_extend_within_into_partial` returns the vector with every completed clone. The API supports elements with explicit disposal obligations. Out-of-range indices and a failed reservation return the original vector. Rust accepts a wider range of bound spellings and invokes `Clone` itself. [Checked library](../../std/vector_extend_within.vive) · [Owning client](owners.vive) · [Mandatory-disposal client](tickets.vive)

`vector_extend_copy_within<T>` reserves capacity through the same checked range operation, then copies directly into the vacant tail. The element must permit copying. The clone-by-element path handles an observable clone callback.

The [typed workload](workload.vive) defines `extend_work` for
bulk words, individual words and two-word owners. The [driver](client.py)
selects a provider and instantiates the family. Both clone paths end
the source loan before appending. The owner path copies both payload
words. After the timed call, `within_trace` takes the residents from the
back and writes each tag at its original index.

The Rust 1.88 owning replay covers 1,046 histories, 750 invalid ranges and 120 actual clone panics. Seventy panics followed a successful append. Rust checked all 714 clone sources against the original residents. The native clients matched contents and release order, including 774 denied allocations and 16,470 releases. For words, 532 cases include full-width salts, 396 invalid ranges and 552 separately replayed allocation denials. Release and fatal ASan/UBSan/LSan builds agree with both Rust and the typed Reference on their shared cases. The checker rejects overlapping mutation, a source attributed to a different edit and an edit forged outside the library. Two Lean lemmas cover borrowing an original resident after a prefix was appended and preserving a clone on a refused full-buffer put. [Owning replay](check.py) · [Word replay](words.py) · [Source proofs](Range.lean)

## Performance

One operation extends a fresh, prepared vector. The common driver checks every resulting element after the clock. The C++ comparator reserves once and pushes copies from the original indices. For owners, all three implementations copy both stored words of an independent heap allocation and verify them after the operation. The Rust arm calls the standard `Vec::extend_from_within`. [Instructions](results/instructions.tsv) · [Elapsed time](results/elapsed.tsv)

With 65,536 elements and a middle range of 32,768 words, the original scalar loop took 524,315 instructions. The generic protocol took 393,247, the initialized-tail bulk copy 276,677 and Rust 262,159. Into spare capacity the bulk path took 13.18–13.20 µs in its Rust pairs, versus 7.32–7.53 µs in Rust. In separate pairs the scalar loop took 32.50–32.88 µs. When the same operation relocated the vector, the bulk path took 70.43–70.47 µs versus 80.61–81.48 µs in Rust. For two-word owners, spare growth took 422–424 µs in Vive and 524–537 µs in Rust.

Each of 60 cells uses eight admitted balanced pairs across two worker placements. There were 1,284 native processes including calibration, with 480 of 582 pairs admitted. The minimum admitted CPU/wall fraction was 0.98963 and the parked sibling recorded zero busy ticks in every admitted child. These elapsed results use the `07792f6d` issuer. The functional clients also passed on public D59 issuer `aaf0e9e2`. The 140 whole/region instruction profiles compare each worker’s toggled count with its inclusive edge in the full lifecycle. [Product and profile driver](perf.py) · [Timed products](clock.py)

## Replay an interrupted extension

The runner follows clone attempts and compares the surviving prefix with Rust after an interrupted extension. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
python3 bench/vector-extend-within/check.py "$PWD" "$(mktemp -d)/vector-extend-within"
```
