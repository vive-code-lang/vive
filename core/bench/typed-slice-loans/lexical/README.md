# Forwarding two mutable children

`edit_lexical_halves` lends the two initialized ranges of a vector to `apply_siblings`. The caller gets its owner back on either ordinary exit. `edit_forwarded_halves` adds an ordinary typed forwarding call before reaching the same callback. Each exchange returns the displaced value into the caller's replacement slot. If a later exchange refuses, earlier edits remain in the root. [Direct client](halves.vive) · [Forwarded client](forward_pair.vive) · [Single-child helper](replace_child.vive)

From the repository root, build Core and run either client against the safe Rust control. The receiver compares 2,450 normal cases, 112 allocation-fault inputs and each of the six original payload identities. It writes the observed custody rows to the selected output directory. [Receiver](../check.py)

```sh
(cd core && lake build)
CC=gcc python3 core/bench/typed-slice-loans/check.py --client direct --out /tmp/vive-direct
CC=clang python3 core/bench/typed-slice-loans/check.py --client forward --out /tmp/vive-forward
```

A repeated child, an aliased parked owner and a fault with a parked mandatory resource each refuse during checking. [Repeated child](repeated_child.vive) · [Aliased owner](wrong_root.vive) · [Pending resource](parked_fault.vive)

## Swapping inside a child

`slice.swap child i j` checks both offsets against that child's own length before touching the backing. Equal valid indices succeed. A child can reverse its complete original residents without a replacement value. The checked reference operation preserves the backing capacity, allocation state and cells outside the child. [Library](../../../std/mutable_slice.vive) · [Reference and sibling proof](../../../Vive/Values/ExclusiveSliceBounds.lean)

At `98e46100` the public checker and normal native export rejected a swap through an immutable slice. The owning suite matched Rust 1.88 for 3,500 split/swap/reverse histories, comparing every original allocation's tag and release order. An independent 45-case reference replay and five setup allocation refusals passed. The forwarded-exchange regression suite retained its 2,450 stock histories. [Rust oracle](swap_stock.rs) · [Reproduction](check_swap.py)


### Cost of reversing disjoint children

On a Xeon Platinum 8573C, `56c037ad` reversed 65,536 words in 27.6–27.8 µs across two layouts. Rust 1.88 took 9.8–9.9 µs and Clang++ 18 took 20.8–20.9 µs. Reversing the two 8,192-word children separately took 7.0 µs in Vive and 2.5 µs in Rust. A valid empty reversal took 19–20 ns across all three implementations. Initialization, full readback and disposal fall outside every timed interval. All 40 cells admitted eight balanced pairs per layout and comparison, with a minimum CPU/wall ratio of 0.9985 and no parked-sibling ticks. [All paired times](results/child-reverse-elapsed.tsv)

Vive moves a pointer and length for each `owner`. The stock `Box<u64>` and `unique_ptr<uint64_t>` control moves a single pointer. The 65,536-owner interval took 44.4–44.6 µs in Vive, 10.7–10.8 µs in Rust and 21.7–21.8 µs in Clang++. To compare equal-width descriptors, run the same producer with `--match-owner-layout`. That control uses Rust boxed slices and a C++ owning pointer plus its extent. All three languages allocate one to four words per owner and use the moved extent to read the last word after reversal. The original timings above use single-pointer boxes. [Control producer](reverse_perf.py)
