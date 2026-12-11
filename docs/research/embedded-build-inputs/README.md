# Explicit dependencies for embedded Lean text

When Lean evaluates `include_str`, the file contents become part of the compiled module. Lake needs a dependency on that file to rebuild the module after an edit. The example below shows the failure with a warm build, verifies the edited contents in a cold build, then repairs the dependency and tests a second edit. [Original issue](https://github.com/vive-code-lang/vive/issues/314)

## Check an embedded Core source

In Core, declare the file as an `input_file` in [the Lake configuration](../../../core/lakefile.toml) and add its target to the embedding library’s `needs`. When a worker imports a sibling, embed both files. For example, the finite-input scan needs `ieee_bits.vive` and its static table from `ieee_formats.vive`. [The embedded loader](../../../core/Vive/Source/Embedded.lean) reads the import rows and binds their declarations before checking the worker.

With the [Core toolchain](../../../core/lean-toolchain) and Python installed, run the integration target from the repository root.

```sh
make test-core-build-inputs
```

The [embedded-source check](../../../core/tests/integration/embedded_sources.py) exports the [byte search](../../../core/spec/examples/utf8-octet-search.vive) and [finite-input FMA loop](../../../core/bench/optimizer/finite-fma/accumulate.vive), then edits each included `.vive` file in a temporary Core checkout. It checks that the embedding module needs a rebuild and that an unrelated module stays fresh. Finally it appends invalid source to `word_byte_lanes.vive` and requires the rebuilt exporter to diagnose that file. The target also runs the [native artifact checks](../../../core/tests/integration/native_artifacts_check.py).

## Reproduce the missing dependency

The [toy project](tests/lakefile.toml) embeds two files in `Toy.Payload` and registers only `watched.txt`. The [fixed configuration](tests/lakefile.fixed.toml) registers both. The witness prints two strings from its compiled module. Run this block from the repository root with the [toy’s Lean 4.19.0 toolchain](tests/lean-toolchain). It uses two disposable copies of the fixture.

```sh
(
  set -e
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  fixture=docs/research/embedded-build-inputs/tests
  cp -R "$fixture" "$work/warm"
  cp -R "$fixture" "$work/cold"
  cd "$work/warm"

  lake exe witness
  printf 'H1\n' > input/hidden.txt
  lake exe witness
  cp input/hidden.txt "$work/cold/input/"
  (cd "$work/cold" && lake exe witness)
  printf 'W1\n' > input/watched.txt
  lake exe witness
  cp lakefile.fixed.toml lakefile.toml
  lake exe witness
  printf 'H2\n' > input/hidden.txt
  lake exe witness
)
```

| Control | Build | Witness output |
| --- | --- | --- |
| A | Initial build with `W0` and `H0` | `W0:H0` |
| B | Change only the unregistered input to `H1` and rebuild | `W0:H0` |
| C | Build the same inputs in a cold workspace | `W0:H1` |
| D | Change the watched input to `W1` in the warm workspace | `W1:H1` |
| E | Register the hidden input and rebuild | `W1:H1` |
| F | Change only the newly registered input to `H2` and rebuild | `W1:H2` |

B and C compile the same files. Their different outputs isolate the stale warm build. D shows that changing the registered file also picks up the edit to the hidden file. E changes the configuration, which can trigger a rebuild on its own. F demonstrates that subsequent edits to the second file now trigger a rebuild. The [independent expected outputs](cases.json) include the final newlines.

## Inspect the recorded Linux run

The original run used Lean 4.19.0 and byte-traced inputs (`text = false`). All twelve build and witness commands exited 0. The study recorded identical witness sizes and digests for A and B and compared their saved module products. Its scope is dependency tracking in this toy. Core uses text-mode inputs and has its own integration check above. For the implementation, see the [Lean elaborator](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/BuiltinTerm.lean#L339), [Lake dependency traces](https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/Lake/Build/Module.lean), and [Lake input-file tests](https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/tests/inputFile/test.lean).

From the repository root, use authenticated `gh` to [restore the evidence](../../artifacts/README.md#restore-evidence).

```sh
python3 scripts/artifacts.py restore embedded-build-inputs --from release
```

The [release asset](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05) `core-include-trace-control-20261107.tar.gz` restores to `docs/research/results/core-include-trace/`. It retains 130 members totaling 284,073 bytes, including 60 module products, the source edits, command output and an audit that reads the saved files. The producer retired both build caches and the witness executables after inspection. Their A/B equality is a recorded observation. The [original study report](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/docs/research/embedded-build-inputs/README.md) describes the tooling and cleanup at that checkpoint.
