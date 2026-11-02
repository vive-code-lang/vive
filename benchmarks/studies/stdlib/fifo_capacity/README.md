# Checked FIFO capacities at cleanup

The original capacity experiment measured the two-buffer FIFO and the checked ring in separate instrumented executables. It recorded front or ring capacity, back capacity, live elements at cleanup entry, refills, transferred elements and released owners. The word and owning workloads used ten lengths and four schedules, giving 160 native snapshots. The Rust and C++ controls belong to the companion lifecycle timing experiment. [Original instrumenter](https://github.com/vive-code-lang/vive/blob/c46416acb346f0717d95184a37c3f797a3c93acd/core/bench/compare-fifo/capacity.py) · [Original native dispatch](https://github.com/vive-code-lang/vive/blob/6e48d320dc2bc939cf5206d856091165f965b22d/core/bench/compare-fifo/results/capacity-dispatch.jsonl.gz) · [160 published rows](https://github.com/vive-code-lang/vive/blob/6e48d320dc2bc939cf5206d856091165f965b22d/core/bench/compare-fifo/results/capacity/capacities.tsv)

Both representations initially request at most 16 elements. The two-buffer FIFO appends to its back and refills an empty front by transferring the back in reverse. The ring pops from its current head. The workloads fill and drain, drain batches of 256, alternate around 1,024 live items, or destroy the partially consumed queue. Every observed owner release checks the expected FIFO sequence and both payload words. The refill counter excludes moves during cleanup. [Queue source and schedules](https://github.com/vive-code-lang/vive/tree/c46416acb346f0717d95184a37c3f797a3c93acd/core/bench/compare-fifo) · [Allocation and release tracing](https://github.com/vive-code-lang/vive/blob/c46416acb346f0717d95184a37c3f797a3c93acd/core/bench/compare-fifo/capacity_trace.h)

```sh
python3 benchmarks/studies/stdlib/fifo_capacity/prepare.py \
  --repo . --cache /tmp/fifo-capacity --cc clang-18

./benchmarks/bench study stdlib-fifo-capacity-snapshots \
  --cache /tmp/fifo-capacity --artifacts /tmp/fifo-capacity-quick

./benchmarks/bench study stdlib-fifo-capacity-snapshots \
  --cache /tmp/fifo-capacity --full --artifacts /tmp/fifo-capacity-full

./benchmarks/bench study stdlib-fifo-capacity-original-processes \
  --cache /tmp/fifo-capacity --artifacts /tmp/fifo-capacity-recorded
```

The source builder uses Lean 4.19 to reissue the original `c46416a` programs. It compiles the historical instrumentation with Clang at `-O2`. The normal default observes 4,096 words in 256-item batches and early cleanup of 1,024 owners, once for each representation. The full selection runs all ten original sizes, from zero through 65,536. The original-processes selector checks each retained PID, successful status and reported digest against the independent lifecycle model and every field of the published table. It requires the Git source history and Python.

The fresh Xeon build reproduced all four uninstrumented C exports, all four instrumented C units and the 160-row capacity table byte-for-byte. The complete normal run checked 569,728 owning releases. The quick, complete and recorded commands took 0.136, 0.473 and 0.353 seconds respectively. At 65,536 elements, the alternating two-buffer FIFO kept front and back capacities of 1,025 and 2,048 and performed 64 refills that transferred 65,536 elements. The checked ring retained one 2,048-element backing. [Fresh native snapshots](source-built.json.gz) · [Qualification](qualification.json)
