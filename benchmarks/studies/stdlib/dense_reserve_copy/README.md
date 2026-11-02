# Dense occupancy copy during a one-slot deque reserve

The released word deque takes 12.90–14.45× Rust's time to reserve one additional slot for 65,536 contiguous residents. The source-built diagnostic links the unchanged post-unification `ring_work` and clock objects into one executable. Its `ordinary` name delegates to the original `memmove`. Its `tail` name writes the eight new occupancy bytes. The two names address the same executable. An owning descriptor requires sixteen new bytes. Both paths check that the exact reserve reached one matching occupancy move per call. Every resulting resident, capacity, returned digest and original owner refusal is checked. [Original reserve study](../ring_reserve_clocks/README.md) · [Standing investigation #170](https://github.com/vive-code-lang/vive/issues/170)

```sh
./benchmarks/bench study stdlib-deque-dense-reserve-copy
./benchmarks/bench study stdlib-deque-dense-reserve-copy -- --full --trace
```

Use `--cache DIR` for a prepared ring reserve build containing both `products` and `reserve-clocks`. The ordinary command measures one genuine 65,536-word contiguous reserve under one link placement, against its same-image ordinary call and the original Rust `VecDeque` program. The full command runs both payloads and placements, two balanced seeds and eight paired blocks. `--trace` stops at the real `ring_start` and `ring_stop` and records libc allocator and resolved copy calls. The register observer requires Linux x86-64, glibc and GDB. Its times include debugger overhead and are excluded from the paired clocks.

On the Xeon, all sixteen consecutive contiguous word reallocations stayed in place under both checked issuers and Rust. Vive requested 589,833 bytes, then moved 65,536 occupancy bytes eight bytes to the right. All 65,536 source bytes were verified equal to one inside each marked region. Rust requested 524,296 bytes and made no copy. Writing the eight new bytes brought the controlled word reserve to 0.077–0.083× the ordinary checked program and 0.860–0.963× Rust, across two seeds and two link placements.

With owners, glibc moved the backing allocation in fourteen of sixteen repeated calls for each role. Each moved checked allocation copied 1,114,120 bytes and then moved its 65,536 occupancy bytes. Each moved Rust allocation copied 1,048,584 bytes. The occupancy-tail substitution changed the owning call to 0.969–1.012× ordinary and 1.057–1.066× Rust. The fresh-process one-call trace separately records both contiguous and wrapped words/owners. Wrapped words move 262,144 payload bytes under both checked and Rust implementations.

The control relies on an entirely occupied, contiguous ring and the observed eight- or sixteen-byte shift. A general implementation needs an established dense-layout fact or a storage representation that avoids shifting all flags. [Region-level evidence and paired summaries](qualification-linux.json) · [Every physical observation](measurements-linux.json.gz)
