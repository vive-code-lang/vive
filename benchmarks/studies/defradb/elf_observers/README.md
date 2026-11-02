# DefraDB application and numeric ELF measurements

The application study measures the original Go and Rust command-line products, their symbol-bearing builds and the Rust safe-ICF linker control. The numeric study measures four small shared libraries implementing the Int64 operand. Each study reports the full file size and the ordered program-header file extents. Both use the original ELF reader from published Vive revision `dab5e9b968`.

```sh
./benchmarks/bench study defradb-original-cli-elf-symbols
./benchmarks/bench study defradb-numeric-control-elf --clang /path/to/clang
```

The application command checks out Go DefraDB `a19570c8200a4e4d98fb572183157e828379cb98` and Rust DefraDB `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`. It uses upstream's default `make build` with Go 1.26.10, GNU `strip --strip-all`, and Cargo's locked default CLI release with Rust 1.98.0. It builds the Rust diagnostic with `-C strip=none` and the independent linker variant with `-C link-arg=-Wl,--icf=safe`. The Go and Rust programs expose different capabilities. The measurements retain their separate deployment scopes. [Original Go/Rust baseline operator](../../../../experiments/defra_baseline.py) · [Original linker operator](../../../../experiments/defra_linker_control.py)

GNU `nm -C -S --defined-only` supplies the original symbol-attribution algorithm. The receiver counts overlapping text and weak-symbol ranges once. It checks every executable section of the Rust diagnostic against the shipping executable before assigning that diagnostic's unique bytes to the shipping program. The original retained-family operator rereads the same physical `nm` inventory and independently computes its total. [Retained-family operator](../../../../experiments/retained_families.py)

The numeric command runs the original Go oracle, Rust no-std reference and checked dev/size/speed native and Wasm products on 2,169 operand pairs. Only the three native files and Rust reference contribute the four ELF measurements. The reconstruction uses the linker shipped with Rust 1.98.0. The historical command names the `stable` sysroot’s LLD and explicitly pins the Rust reference compiler to 1.98.0. The archived record does not identify the separate stable-linker version. The historical compiler was unbranded Arch Clang 18.1.8. Install the pinned Rust toolchain with `rustup toolchain install 1.98.0 --profile minimal`. Go, Node, GNU binutils and a Linux x86-64 host are also required for the source-built numeric command. [Numeric operator](../../../../experiments/defra_counter.py) · [Original checked source](../../../../examples/defra/int64_counter.vive)

Use `--history` to read the five frozen reports at the named Vive revision. The application reports contain 60 original values across ten selectors. The numeric report contains 36 values across four selectors. Use `--stage-only` to stage the pinned source. `--go-source` and `--rust-source` accept existing Git checkouts at the specified pins. `--repo` accepts a Vive Git store containing `dab5e9b968`. A shallow checkout can obtain that published commit with `git fetch origin dab5e9b968d55ea0c5eabfc642de5db5e191b610`. `--cache` selects an isolated build directory, and `--output` writes the physical measurements.

Use `--products DIR` to inspect supplied files. The application directory contains `go-cli-default`, `go-cli-stripped`, `rust-cli-default`, `rust-cli-symbols` and `rust-cli-icf-safe`. The numeric directory contains `dev.so`, `size.so`, `speed.so` and `rust-reference.so`. The application command's `--upstream-ci` mode inspects the saved public Linux shipping binary from the same Rust revision. The shipping ELF identifies Rust 1.99.1 and LLD 23.1.1 in its compiler comments. Its measured size is 59,854,240 bytes. [Original upstream Rust workflow](https://github.com/sourcenetwork/defradb.rs/actions/runs/40050283841)

## Linux qualification

The source-built receiver inspected all 96 original numeric fields across 14 selectors. Sixty-four values matched the archived quantities. The separate supplied-file command produced the same application measurements. [Full per-field comparison](qualification.json)

| Product | Archived file bytes | Source-built file bytes | Matching segment extents |
|---|---:|---:|---:|
| Go shipping | 281,161,648 | 280,982,880 | 7/14 |
| Go stripped | 196,310,904 | 196,278,152 | 7/14 |
| Rust shipping | 60,249,696 | 60,303,136 | 7/12 |
| Rust safe ICF | 60,249,696 | 60,303,136 | 7/12 |
| dev numeric | 4,392 | 4,560 | 8/8 |
| size numeric | 1,752 | 1,752 | 8/8 |
| speed numeric | 1,760 | 1,760 | 8/8 |
| Rust numeric | 1,784 | 1,784 | 8/8 |

The original interval-union operator attributed 91,918,838 Go symbol bytes and 46,614,945 Rust symbol bytes in the fresh products. The archived totals were 91,950,519 and 46,626,264. The Rust shipping and diagnostic images had identical bytes in all four executable sections. The original retained-family operator also counted 46,614,945 bytes. Safe ICF saved zero bytes, and the fresh shipping and safe-ICF ELFs were byte-identical.

All 32 numeric program-header extents matched. The three release/reference files matched their archived whole-file sizes. The development file was 4,464 bytes in an earlier source directory and 4,560 bytes in the normal replay directory, versus 4,392 archived. Its debug string tables grow with the build path. Each of the four fresh numeric ELF byte streams differs from its archived binary digest.

The separately retained upstream CI Rust image was 59,854,240 bytes at the same Rust program revision. Its ELF records Rust 1.99.1 and LLD 23.1.1. The fresh source-built shipping image records Rust 1.98.0 and LLD 22.1.8. These are distinct compiler products. [Upstream CI run](https://github.com/sourcenetwork/defradb.rs/actions/runs/40050283841)
