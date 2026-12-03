# Reproduce the feasibility experiments

`./vive experiment` runs the probes behind Vive’s original feasibility studies. Each probe writes a JSON report to `docs/vive/results/<probe>.json`. Running it in your checkout replaces the tracked report. For measurements of the current compiler and its applications, use the [benchmark suite](../benchmarks/README.md).

## Try the resource checker

From the repository root on Linux with Git, tar and Python 3.11 or newer, export the runner and its inputs at `HEAD` to a scratch directory. The resource probe uses the Python standard library.

```sh
trial=$(mktemp -d)
git archive HEAD vive experiments examples/prototype examples/defra \
  requirements.txt requirements/research.txt | tar -x -C "$trial"
(cd "$trial" && ./vive experiment resources)
```

Open `$trial/docs/vive/results/resources.json` and find `raw-leak` under `fixtures`. It passes because the checker reports the expected `R001` for a handle left open at return. Under `runtime_faults`, the `close-timeout` trace shows a local abort and zero live handles. These scenarios use a simulated SSH session, so the count describes handles held by the local driver. [Saved report](../docs/vive/results/resources.json)

## Choose a probe

Substitute a name from the table for `resources` in the command above. Read the JSON alongside the corresponding study. Generated programs and binaries go under `$trial/experiments/out/`.

| Probe | What to inspect | Additional tools for Linux x86-64 |
| --- | --- | --- |
| [`resources`](../docs/vive/11-evaluation.md#resource-experiment) | Expected diagnostics for acyclic resource paths and cleanup events after simulated faults. | Python only |
| [`parallel`](../docs/vive/11-evaluation.md#parallel-experiment) | On a synthetic graph of 96 queries, a warm run recomputes zero queries, a private edit one, and a public edit twelve. | Python only |
| [`size`](../docs/vive/12-results.md#checked-arithmetic-artifacts) | Arithmetic kernel outputs and file sizes across native and Wasm profiles, with a native Rust control. Inspect `artifacts` and `unrun` even on exit 0. | Clang with Wasm support, Node, Rust, ELF and Wasm linkers, `readelf` |
| [`size-optimization`](../docs/vive/14-size-optimization.md) | ELF sections, overflow traps and warm call times across compiler and linker settings for the same kernel. | Clang, Rust, LLD |
| [`generic-sharing`](../docs/vive/14-size-optimization.md#avoid-duplication-across-many-types) | File sizes and timings for shared and specialized code over synthetic record layouts. Z3 checks the bounds used for field access. | Clang, Rust, pinned Python dependencies below |
| [`defra-counter`](../docs/vive/15-defra-baselines.md#reproduction) | Wrapping addition of two signed 64-bit counter values against independent Go and Rust functions. | Clang, Node and the pinned toolchains and DefraDB checkouts from the study |

`all` runs `resources`, `size` and `parallel`. `all-research` adds `size-optimization` and `generic-sharing`. The build driver can use the ELF and Wasm linkers bundled with Rust. To run those five probes with the pinned solver, use the same scratch directory.

```sh
(cd "$trial" && python3 -m venv .venv &&
  .venv/bin/pip install -r requirements/research.txt &&
  ./vive experiment all-research)
```

Run `defra-counter` separately after the checkout and toolchain setup in its study. It reads DefraDB source files under `$trial/.research-cache/` and builds its own small Go and Rust programs.

The [Bend 2 study](bend-study/README.md) has its own runner in the original checkout. For commands to check or build individual numeric programs, see the [numeric frontend guide](../docs/vive/18-domain-frontend.md).

When reporting a fresh run, include the Git revision you exported, the tool versions, the host and the targets that actually ran. Keep the original study’s report with its original measurements. Use the [artifact guide](../docs/artifacts/README.md) to retain new evidence, then discard the scratch directory.
