# Adjacent deduplication

`vector_dedup<T:key>` preserves the first original element of each consecutive equal run. A later equal element separated by another key is retained. The algorithm scans the live vector once, moves new survivors into the next open prefix slot and drops the duplicate tail. It retains the vector's allocation and uses constant extra space. [Checked implementation](../../std/dedup.vive)

The native tests cover all ternary inputs through length seven, longer runs, nonadjacent duplicates, alternating words and mixed runs. Equal-content owners receive independent allocations. The oracle verifies the retained physical addresses in order, every discarded pointer exactly once, and zero extra allocations. Refused construction exercises every allocation boundary. Selected traces also run through the reference interpreter.

```sh
CC=clang python3 bench/vector-dedup/check.py
CC=gcc python3 bench/vector-dedup/check.py --sanitize
```
