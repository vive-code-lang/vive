# Split entry points for a cloned-document FIFO

The component owns the upstream Rust76 `Doc` type. Each child constructs 4,096 documents, clones them through a bounded FIFO, drops the displaced documents, drains the surviving window and checks its full digest. Rust, Clang++ and the previous checked typed entry use one linked component program. The separately linked split program calls the same nominal checked API after the exporter moves the guarded raw entry into its own C unit.

```sh
./benchmarks/bench study queues-splitting-raw-and-typed-entries-for-cloned-document-windows
./benchmarks/bench study defradb-fifo-split-function-sizes
```

Use a Linux x86-64-v3 host, Lean 4.19.0, Clang and Clang++ 18, Rust/Cargo 1.88.0 and GNU binutils. The default prepares the original document and component sources, both owning exporters, both C archives and the two complete executables. `--repo PATH` supplies the Vive Git history and `--rust-repo PATH` supplies the upstream Rust checkout at `76e33a06a85d4e5108a59f2aac92070df70e51de`. The normal fetches the component’s locked Cargo dependencies. A warmed dependency cache can use `--offline --cargo-home PATH`. Set `--cache DIR` to reuse complete products, or use `--prepare-only` to build the selected products ahead of observation.

The bounded clock keeps all four original widths and balances the four participants across four short blocks per width. `--full` restores the original functional cases, pilot calls, per-width repeats and measured process order. `--seed N` supplies an independent order within each block. `--width 65` runs one width and `--check-only` performs the output comparisons. The symbols command measures the actual object members with GNU `nm -S --radix=d`. Both commands retain `--regrade` for reading the original captured outcomes.

The before exporter combines the original held source changes with a public owning-compiler base. The split exporter adds the original change to `HostOwnedExport.lean`. Both use the same fixture, source library, Rust bindings, Clang settings and upstream Rust document. The clock observes the FIFO scan inside the component process. The complete database query and its server lifetime are separate workloads.

On the Linux Xeon, the prepared ordinary command ran 20 boundary checks and 64 timed children in 0.438 and 0.449 seconds. Each complete run checked 112 boundary histories before running 32 pilots and 192 timed children. Two complete runs took 33.871 and 33.372 seconds. The idle sibling accumulated three and eleven busy ticks over those respective runs. The original 192 measured children remain independently selectable with `--regrade`.

| Document window | Split / Rust | Split / Clang++ | Split / earlier typed window |
|---:|---:|---:|---:|
| 1 | 1.064 / 1.064 | 1.019 / 1.031 | 0.990 / 1.002 |
| 2 | 1.082 / 1.060 | 1.058 / 1.035 | 1.003 / 1.001 |
| 65 | 1.076 / 1.063 | 1.078 / 1.062 | 0.993 / 0.997 |
| 1,025 | 1.061 / 1.059 | 1.015 / 1.021 | 0.973 / 0.983 |

Each cell shows the paired median from the original order and the second balanced order. Splitting the checked entry changed the 65-document median by less than one percent against the earlier typed window. Both source runs retained the gap against Rust and Clang++ at that width. [Tracked 65-document comparison](https://github.com/vive-code-lang/vive/issues/155)

The five original symbol extents all matched. The prior raw function, typed wrapper and internal worker occupied 272, 138 and 966 bytes. The new typed function and raw wrapper occupied 1,040 and 141 bytes. The split static library has the same 19 ordered members as the original. The independent earlier window build matched all 11 generated C files, ten objects and the complete 278,411-byte linked code section of the newly built previous component. The whole ELF files differed outside that section. The original two historical executable paths were absent when the study was restored. [Measured programs, complete child rows and original scope](qualification-linux.json.gz)
