# Exact VecDeque reservation

From `core/`, run `python3 bench/deque-exact/check.py "$PWD" /tmp/vive-deque-exact` after the [collection setup](../collections/README.md#check-the-operation), choosing a new output directory. This checks exact reservation and refusal. The instruction and timing evidence below comes from separate performance runs.

`deque_reserve_exact<T>(deq, additional)` reserves space for the current length plus the additional element count. If the ring already has room it keeps its backing. Growth requests the exact required capacity, which can be odd. Overflow or allocation refusal returns the original deque. Only after allocation succeeds can an occupied run move. The ring moves its low run above the old end when that run fits and is shorter. Otherwise it moves the high run backwards into the extension. Its elements can own resources that require explicit settlement. [Implementation](../../std/owned_deque.vive) · [Ring-index and movement proofs](Exact.lean)

Rust 1.88 and the checked Vive client agreed in 1,450 owner histories, including 675 wrapped rings and 660 non-power-of-two capacities. The comparison observes the split returned by `VecDeque::as_slices`, the logical contents and the order of owner destruction. There were 738 injected allocation refusals, including 42 in the reservation itself. A second client exercised repeated-word resize, ordinary push growth, shrink, regrowth and sorted search in 480 histories. Of those, 360 started the follow-on operation with a non-power-of-two capacity. The two clients also ran 112 and 56 Reference histories respectively. [Owner trace](trace.vive) · [Mixed word trace](mixed.vive) · [Rust comparison and native runner](check.py)

The separate transfer client uses a non-disposable resource containing a tag and an owner. It replayed 2,426 Rust histories, 41,296 native allocation and settlement histories, and 219 Reference executions. Release and fatal sanitizer runs each observed 320,335 original payloads and 276 append donors refilled in their original backing. The mathematical proof checks each descending move against the pre-move slot map. The trace checks exercise the compiled storage operations. The integrated client source was `6fa5c915e571037f4430c5df989b5e28e159f6b7` and the transfer client was issued from `2474ba961`, both with compiler `aaf0e9e22bf7ec7eeb587e323d66f996aaeee549`. [Mandatory transfer client](../deque-transfer/transfer.vive) · [Transfer replay](../deque-transfer/check.py)

## Native performance

The [region driver](perf.py) instantiates the [same native worker](cost.vive) for each reserve policy and payload. It uses the [sorted ring constructor](seed.vive) from the [owner](trace.vive) and [mixed word](mixed.vive) histories. Pass the earlier checkout's `core` directory for the previous standard library. The previous arm uses geometric reserve unless you select `--previous-exact`. Use a single issuer that accepts these clients and both libraries. From `core/`, set `RUSTC` to Rust 1.88 and `previous` to that directory. The build runs the digest controls. Counting also requires Callgrind.

```sh
out=$(mktemp -d)
for kind in word owner; do
  python3 bench/deque-exact/perf.py build "$PWD" "$previous" "$out" "$kind"
  python3 bench/deque-exact/perf.py count "$out/$kind" "$out/count-$kind"
done
```

The timed worker covers reservation, ring relocation and any requested endpoint rotations. Construction and final destruction occur outside that interval. The input has either plain 64-bit elements or separately allocated two-word payloads. The four roles are exact Vive, geometric Vive on the same new source, geometric Vive on the prior source, and Rust `try_reserve_exact`. Products came from `2eaa5b63ff09ff529328eb8ecb428ec5a1db8329` with the same `aaf0e9e2` compiler and prior library, Clang 18.1.3, and Rust 1.88. [Native clients](perf.py) · [Rust worker](cost.rs) · [Instruction counts](results/instructions.tsv)

On an Intel Xeon Platinum 8573C, a full wrapped ring of 65,536 words grew by one in 51.6–51.8 µs for Vive and 5.28 µs for Rust when the two ran in pairs. With owners the corresponding medians were 115.3–116.5 µs and 74.7–75.0 µs. Against prior geometric Vive, exact growth of the word ring took 51.7–51.8 µs versus 133.0–134.3 µs. These times include allocation and resident movement together. All 84 cells have eight admitted pairs in each of two payload studies, with 1,746 native process observations, 672 admitted pairs and zero sibling busy ticks in those pairs. [Paired elapsed nanoseconds](results/elapsed.tsv)
