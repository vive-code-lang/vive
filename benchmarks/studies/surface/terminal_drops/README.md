# Terminal scalar drops

Run the two failure-policy clients on Linux with Clang 18, GNU binutils and Lean 4.19.

```sh
./benchmarks/bench study surface-terminal-drop-artifacts --artifacts /tmp/vive-terminal-drops
./benchmarks/bench study surface-terminal-drop-artifacts --original --artifacts /tmp/vive-terminal-drops-full
```

The first run builds each public revision’s Core issuer and declaration query in the benchmark cache. Use `--sources DIR` to reuse prepared trees at `DIR/11bdac21` and `DIR/33c16de9`. Each tree contains its own `surface/` and built `core/`.

Each source state emits an inline replacement policy and an inline preservation policy. The driver links the original provider and host, executes every distinct returned kind and payload, and compares the physical allocation, I/O and event observations. `--original` runs the entire original-provider corpus. The JSON records Core, generated C, linked ELF and optimized machine-text extents against their original measurements. Retained artifacts include the two checked sources, two C units, binaries, inputs, outputs and size listings for each state.

The original Linux products used Arch Clang 18.1.8 with the October 1, 2024 base-devel snapshot. Pass its compiler wrapper with `--clang` for exact original extents. The independent Ubuntu Clang 18.1.3 control and original values are in the [measured report](../../../results/2026-11-02-history/surface-settlement-terminal.md).
