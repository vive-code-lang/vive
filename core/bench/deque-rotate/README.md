# Public deque rotation

With spare capacity, both directions move the shorter side across the vacant slots. The loop moves individual residents for distances below 12. For longer turns it moves a contiguous piece up to the first wrap of either the source or the destination, then continues from there. A destination can overlap its own source. Each endpoint wraps at most once, so at most three pieces suffice. The [rotation proof](../../Vive/Core/Reference/Library/WordDeque/Rotate/Reader.lean) bounds Reference instructions independently of length. One interval move counts as one instruction, while native memory traffic grows with the distance moved.

The [Rotation family](workload.vive) constructs a wrapped ring by pushing the first half of its inputs at the front and the rest at the back. It rotates left or right by a quarter of the length, drains from the front, folds the values in order and frees the backing store. The full cases request capacity equal to the element count. The spare cases request twice that count. Two-word owners have a separate allocation for each payload.

The [word](rotate_words.vive) and [owner](rotate_owners.vive) entries instantiate that family with the [public rotations](rotate_method.vive). The [composed control](composed.vive) instantiates it against an earlier Vive checkout and rotates by individual pop and push calls. Rust uses `VecDeque::rotate_left/right` with the same reservation. C++ uses `std::rotate` over `std::deque`, which has no reserve operation. Its full and spare labels describe the corresponding Vive and Rust cases. This workload times a call to public rotation. [Individual deque operations](../deque-gap/README.md) have their own workload and timing history.

From a built Core checkout, select a built previous Core checkout and a reserved CPU. The previous compiler must accept the composed client. It uses the standard library in that checkout.

```sh
python3 bench/deque-rotate/measure.py --out /tmp/deque-rotate \
  --previous-core /path/to/previous/core --previous-revision <previous-commit> \
  --source-revision <current-commit> --cpu <reserved-cpu>
```

Small inputs also run in the interpreter. Every native run checks the ordered result. Allocation audits run separately from the 24 paired timing blocks at 4,096 and 65,536 elements. [Resource ownership and wrap checks](../deque-gap/check_rotate.py)

[Timing results](RESULTS.md)
