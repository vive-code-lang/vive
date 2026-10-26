# FIFO lifecycles with two buffers

The candidate stores a reversed front and an append-only back. A pop with an empty front reserves enough space to transfer the whole back in reverse. This refill can refuse allocation on a nonempty queue. The caller distinguishes refusal from exhaustion. Push, refill, observation, cleanup and all owner releases run in ordinary checked Vive. The candidate source comes from Entrypoints’ FIFO experiment, with its import relocated to the benchmark directory. [Candidate](fifo.vive) · [Checked ring adapter](deque-api.vive)

Both Vive clients request capacity `min(n,16)` at construction. Rust uses the same request for `VecDeque`. The C++ secondary control uses `std::deque`, which does not expose a reserve operation. Each client pushes the same IDs and observes the same prefix. Unobserved owners are destroyed in FIFO order. A timed iteration includes construction through final destruction. All workloads run for both words and separately allocated two-word owners.

| Mode | Schedule |
|---|---|
| Fill and drain | Push all `n` then observe and release all `n`. |
| Batches | After every 256 pushes, observe and release the oldest 256. Drain a final partial batch. |
| Alternating | Keep up to 1,024 residents. Starting at push 1,025, pop one after each push. Drain the remaining queue. |
| Early teardown | At the halfway point, observe the oldest quarter. Push the remaining half, then destroy the live tail without adding it to the digest. |

The two-buffer FIFO explicitly disposes its remaining items in logical order, including the still-appended portion of the back. The ring and Rust controls pop and drop the remaining owners in logical order. The untimed audit instruments the two generated Vive clients, records their actual capacities and refills, and checks every payload’s two words at release. It compares those observations to a separate queue-length model. The timed clients use the original runtime and source.

From `core/`, run `python3 bench/compare-fifo/measure.py --out PRODUCTS --previous-core "$PWD" --previous-revision SOURCE --source-revision SOURCE --cpu CPU --target-ms 180`. For the untimed check use `python3 bench/compare-fifo/capacity.py PRODUCTS AUDIT` with a fresh audit directory. [Schedule](pattern.vive) · [Rust control](controls.rs) · [Capacity and release checks](capacity.py)
