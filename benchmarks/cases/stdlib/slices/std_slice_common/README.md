# Slice benchmark fixtures

The [word range cases](../std_slice_ranges_word/README.md) use this directory to check full buffer contents while timing only the transfer. Start there for commands, input layouts and units. The helpers here define how the suite builds a trial, validates its outcome and reads the clock.

## Follow a trial through the harness

1. The case’s builder instantiates a Core workload from the retained template and inserts timing markers around the selected operation. It inserts corresponding markers in the C++ control. The Rust control calls the same C clock around its swap or copy. [Builder](../std_slice_ranges_word/source.py) · [Rust control](../std_slice_ranges_word/baseline.rs) · [Clock](clock.c)
2. `checked` runs the named trial and each unnamed boundary trial. It compares the return status and output word with the fixture. A trial with no expected word requires refusal and an intact sentinel in the output slot. The word range fixture represents a refused *swap* inside a successful call by including the refusal in the digest. [Trial checks](scalar.hpp) · [Range trials](../std_slice_ranges_word/workload.cpp)
3. `resident` warms up the selected trial, resets the accumulated clock, runs the requested number of calls and reads the total. Each call constructs its own buffers, times the transfer and returns a digest after draining the buffers. The driver accumulates those digests separately from the elapsed nanoseconds. [Resident driver](resident.hpp)

For a new case, choose the driver by the operation you want to measure. `replay` in `scalar.hpp` measures the entire exported call. `resident` in `resident.hpp` measures the intervals marked inside the call. Keep the markers at the same boundary in each implementation, and set `units_per_call` to the amount of work *inside* that boundary. [Case definition](../std_slice_ranges_word/case.toml) · [Benchmark policy](../../../../POLICY.md)

## Earlier correctness fixtures

The original controls and proofs cover strided ranges, typed splits, inclusive splits, window loans and callback search. Use them to examine those semantics. The word range timings describe the concrete swaps and copies in the case manifest. [Strided ranges](../../../../../core/bench/strided-range) · [Typed-split machine](../../../../../core/bench/typed-split/machine) · [Shared inclusive splits](../../../../../core/bench/slice-split-inclusive) · [Window loans](../../../../../core/bench/slice-windows) · [Callback search traces](../../../../../core/bench/slice-search-by)
