# Appending an original scalar range

`buffer.extend_within buf first stop` moves the initialized length forward after copying the original scalar bits from `[first, stop)` into reserved space. It accepts words, binary32 and binary64. The checker requires exclusive access and rejects owner and record elements, including when the requested range is empty. The native code checks both extents before the first write. The source and tail are disjoint, so the nonempty operation uses one `memcpy`. The Reference success and refusal theorems preserve allocator memory. [Core rule](../../spec/SPEC.md#scalar-buffer-extend) · [Proofs](Semantics.lean) · [Scalar and loan clients](check.py)

The vector provider validates the range and reserves once through the same checked token used by the generic clone API. It uses `buffer.extend_within` even if reservation grew the backing. Generic element cloning continues through the caller’s token, including partial progress. [Vector source](../../std/vector_extend_within.vive) · [Rust range and ownership checks](../vector-extend-within/README.md)

## Check the copied bits

From `core/`, with the [Core tools](../README.md) built and GCC with ASan/UBSan installed, run

```sh
work=$(mktemp -d)
CC=gcc python3 bench/scalar-extend/check.py "$PWD" "$work/append"
```

The [runner](check.py) compares accepted and refused ranges against the original input for words, f32 and f64. The floating-point cases include signed zero and NaN payloads. It checks the resulting bits in release, sanitizer and selected reference runs. On success it writes `$work/append/qualification.json`, including the issuing revision and the [checked example](../../spec/examples/storage-scalar-extend.vive) returning 323. For the public vector operation see [extending from a range](../vector-extend-within/README.md).

To compare the current word worker with the [typed implementation](vector.vive.in) of the elapsed study’s hybrid algorithm, follow the [collection setup](../collections/README.md#check-the-operation) and install Clang 18. The [driver](vector.py) imports the hybrid under the public copy name. The [replay](vector_replay.py) checks both workers against Rust, injected allocation failures and the typed Reference.

```sh
python3 bench/scalar-extend/vector.py build "$PWD" "$PWD" "$work/vector"
python3 bench/scalar-extend/vector_replay.py "$PWD" "$PWD" --installed "$work/current"
python3 bench/scalar-extend/vector_replay.py "$PWD" "$PWD" "$work/vector" "$work/hybrid"
```

To compare the installed worker with another checkout, pass that checkout’s `core/` directory as the last argument to `vector.py build` and use a fresh output directory. Its `std/vector_extend_within.vive` must export `vector_extend_copy_within` in the issuer’s source language. A migrated provider can re-export its original word worker under that name.

## Original elapsed comparison

The compiler implementation at `d0692faa` and the library client at `736caa089` ran with the original `904a86cb` vector source on an Intel Xeon Platinum 8573C. The native worker includes range validation, reservation and scalar writes. Setup and final observation occur outside the interval. Each cell used eight admitted alternating pairs across two code layouts. The 40 cells had 832 native process observations and 320 admitted pairs. The source records 930 Rust word histories, 990 allocator denials, 48 Reference executions and independent scalar bit comparisons for all three element types. [Paired elapsed nanoseconds](results/hybrid-elapsed.tsv) · [Instruction counts](results/hybrid-instructions.tsv)

- For a 32,768-word middle range in a 65,536-element vector with spare capacity, the hybrid took 7.49–7.53 µs against 13.23–13.27 µs for the initialized-tail implementation. Paired with Rust instead, Vive took 7.33–7.56 µs and Rust took 7.56–7.59 µs. The respective worker instruction counts were 262,174 for the hybrid, 276,677 for initialized-tail and 262,159 for Rust.
- When the middle range required relocation, the hybrid took 70.23–70.68 µs against 70.23–70.48 µs for initialized-tail. Paired with Rust it took 70.46–70.86 µs against 80.82–81.01 µs. For whole-range relocation, Vive took 137.45–138.11 µs and Rust took 158.35–158.50 µs in their direct pairs.

The production provider and the later public compiler integration have separate source identities. The original elapsed and instruction measurements above remain tied to their original compiler and clients.

The stock C++ control calls `std::vector::reserve(size + count)` and pushes from the original indices. In direct pairs at 65,536 words, it took 34.54–35.44 µs into spare capacity, 245.18–245.47 µs to grow for the middle range, and 326.00–326.25 µs to grow for the whole range. The matched Clang++ control instead owns a word allocation, requests the same geometric capacity as Vive through `std::realloc`, and uses original, disjoint source bytes. Both C++ implementations build with the same optimization flags as Vive’s native C. [Stock C++ worker](../vector-extend-within/cost.cpp) · [Matched C++ worker](matched.cpp)

## Installed vector against matched Clang++

At the measured revision, the installed word-vector provider used the reserved-tail append only when the original capacity fit the request. Growth kept the initialized-tail path. The 558-target issuer was `5e75ceba`. The measured revision `0f7f26db` has the same Core, runtime and library sources. The Clang++ worker matches the capacity policy, reallocation and initialization. Both sequences are fully checked outside the measured append. Rust 1.88 supplies the stock reference. [Matched C++](matched.cpp) · [Recorded pairs](results/release-elapsed.tsv) · [Instruction counts](results/release-instructions.tsv)

Each cell uses a new vector of 65,536 words on an Intel Xeon Platinum 8573C. The interval measured only the operation, including growth where needed. The two native code placements produced the following medians in direct pairs with the matched Clang++ 18.1.3 worker.

| Operation | Vive | Matched C++ |
| --- | ---: | ---: |
| Empty | 36 ns | 37–38 ns |
| One element with room | 53–63 ns | 48–50 ns |
| Middle range with room | 7.287–7.548 µs | 7.282–7.658 µs |
| Middle range requiring growth | 70.262–70.382 µs | 85.736–85.935 µs |
| Whole range requiring growth | 135.912–136.062 µs | 168.081–168.700 µs |

In separate pairs, middle-range copies with room took 7.445–7.476 µs against 13.069–13.395 µs on the previous initialized-tail provider. Against Rust they took 7.356–7.508 µs versus 7.457–7.595 µs. The complete grid covered 50 cells and 400 accepted pairs across 1,004 fresh native processes. The minimum accepted CPU/wall fraction was 0.984772 and no accepted subject recorded a parked-sibling tick. Four timings in an earlier wall-calibrated interval never admitted a pair. Those incomplete observations are separate from the table.
