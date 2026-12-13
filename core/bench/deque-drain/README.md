# Deque range drain

`deque_drain` transfers the deque into an exclusive cursor over a checked half-open range. Either end yields the original resident. Finishing moves the shorter surviving side and returns the original allocation. Closing with unvisited elements uses their implicit disposer. A caller that owns elements requiring explicit settlement takes those elements before calling `deque_drain_finish_empty`. Invalid bounds return the original deque. Rust accepts additional range forms and panics for invalid bounds. [Deque implementation](../../std/owned_deque.vive)

The [word](word.vive) and [mandatory owner](owner.vive) clients instantiate the same
[operation](trace.vive). They share the [ring setup and disposal](../deque-filter/items.vive)
with retention. The owner stores its tag in a separate allocation.

On compiler `55f2485b`, 8,469 Rust 1.88 cases agreed on yields, survivor order and destruction order. Across 8,508 native word histories and 8,676 mandatory-owner histories, the observer identified 62,167 payload releases. It checked that each original survivor kept its payload allocation and exactly the shorter physical segment moved. Each element type exercised 2,691 wrapped rings and 2,745 closes with elements still pending. The checker and native exporter rejected implicit disposal of a mandatory element, abandonment of a cursor, and movement under a live borrow. [Rust replay](stock.rs) · [Native observer](host.c) · [Refused clients](refusals.py) · [Ring layout proof](Drain.lean)

At 65,536 elements, draining and yielding every owner took 9,764,800 operation instructions in Vive, 11,733,552 in Clang++ and 10,507,535 in Rust. Removing a 16,384-word prefix without visiting it took 180,288 instructions in Vive, 54,197 in Clang++ and 64 in Rust. Vive currently clears each unread slot. The Rust benchmark uses `VecDeque::drain`. The Clang++ benchmark observes the chosen ends and erases the original range in `std::deque`. Its destruction schedule differs from the Rust oracle. The operation counts exclude construction and final destruction of the remaining deque. [All instruction counts](results/drain.tsv) · [Rust comparator](cost.rs) · [Clang++ comparator](cost.cpp)

From `core/`, build `vive` and `nativeC` with `lake build vive nativeC`. Set `RUSTC` to Rust 1.88 and `CC` to a compiler with AddressSanitizer and UndefinedBehaviorSanitizer. The history check compares Rust, Reference and generated C. The [instruction comparison](../deque_regions.py) also needs Clang 18, Clang++ 18 and Callgrind. It outlines the same operation in each arm and checks the count against its call in the full lifecycle.

```sh
out=$(mktemp -d)
python3 bench/deque-drain/check.py "$PWD" "$out/history"
python3 bench/deque-drain/refusals.py "$PWD" "$out/refusals"
lake env lean bench/deque-drain/Drain.lean
python3 bench/deque-drain/cost.py "$PWD" "$out/instructions"
```
