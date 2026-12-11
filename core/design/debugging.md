# Debugging native Vive code

To stop at a `.vive` line, build from the original sources with debug information and open the resulting executable in LLDB or GDB. For a library, open the host that loads it and keep the matching library and symbols. The [imported-call example](#step-through-an-imported-call) shows the stack you should see across two modules.

| Investigation | Build flag | What the build preserves |
| --- | --- | --- |
| Step through a procedure | `--debug` | Named workers and `-g -O0`. Vive skips optional passes and keeps workers out of line. |
| Profile a release build | `--debug-info` | The selected optimization level, named workers and source locations. Clang can record inline calls in DWARF. |
| Locate invalid memory access or undefined behavior | `--sanitize address,undefined` | Debug information and instrumentation in compiled units. Clang needs the sanitizer runtimes for the target. |

Use `--debug` or `--debug-info` with `./vive build FILE`, `./vive build DIR` or `./vive test DIR`. Packages also support `--sanitize`. In an installed wheel, use `vive` in place of `./vive`. Each option keeps frame pointers and disables optional sibling calls. On macOS keep the matching `.dSYM` alongside the binary. On Linux retain the unstripped image or its separate debug file. For a static archive preserve debug information at the final link. See [package targets](packages.md#build-and-run-an-application) for selecting a specific program or test.

## Step through an imported call

The [Core entry](../tests/integration/tooling/entry.vive) calls the [Surface calculation](../tests/integration/tooling/middle.vive), which calls [`increment`](../tests/integration/tooling/arithmetic.vive). At line 4 of `arithmetic.vive`, the test input is the largest unsigned 64-bit word. Adding 7 with `+%` wraps to 6.

Build the fixed-input program directly from the checkout root.

<!-- vive:run -->
```sh
work=$(mktemp -d)
CC=clang ./vive build core/tests/integration/tooling/entry.vive --entry compute \
  --inputs 18446744073709551615 --debug -o "$work/calc" >/dev/null
"$work/calc"
```

```json
{"status":"ok","rows":[{"bank":0,"next":0,"word":6,"receipts":[],"saved":[]}]}
```

Open `"$work/calc"` using the [debugger commands below](#compile-generated-c-directly).
With `--debug-info` the optimizer can replace this fixed calculation with
the constant 6. Use a caller with runtime inputs to profile the addition.

To run the debugger fixture, build `nativeC` and `surfaceCompiler` with
`./dev build nativeC surfaceCompiler`. It uses Clang with its UBSan runtime and LLDB or GDB. The GDB path uses GNU `addr2line` to resolve inline frames. If the linker reports a missing `libclang_rt.ubsan_standalone` archive, install the runtime matching your Clang version. On Ubuntu 24.04 with Clang 18, the package is `libclang-rt-18-dev`.

```sh
python3 core/tests/integration/tooling/debug.py --run
```

At `-O0` the stopped process shows `increment` at `arithmetic.vive:4`, `calculate` at `middle.vive:4` and `compute` at `entry.vive:4`. At `-O2` the debugger can recover the inlined calls from the debug information. The test continues the process and checks the result. Its final build deliberately instruments unsigned overflow, so the expected report points to the wrapping addition. Omit `--run` if the host restricts attaching a debugger. The [fixture](../tests/integration/tooling/debug.py) then resolves the breakpoints from the image and runs the binary separately.

## Compile generated C directly

For an interactive session, build the same entry and a small host from the repository root. `nativeC --debug` emits named workers and line directives. Clang needs its own debug flags to turn those directives into line tables.

```sh
work=$(mktemp -d)
./vive export core/tests/integration/tooling/entry.vive compute vive_calc --debug > "$work/calc.c"
cat > "$work/host.c" <<'C'
#include <stdbool.h>
#include <stdint.h>

extern bool vive_calc(uint64_t, uint64_t *);
int main(void) {
    uint64_t result;
    return vive_calc(UINT64_MAX, &result) && result == 6 ? 0 : 1;
}
C
clang -std=c11 -I core/runtime -g -O0 -fno-omit-frame-pointer -fno-optimize-sibling-calls \
  "$work/calc.c" "$work/host.c" -o "$work/calc"
"$work/calc"
```

The host exits zero after checking the result. Open it with `lldb "$work/calc"` or `gdb "$work/calc"` in the same shell.

| Action | LLDB | GDB |
| --- | --- | --- |
| Set the breakpoint | `breakpoint set --file arithmetic.vive --line 4` | `break arithmetic.vive:4` |
| Start and stop at the addition | `run` | `run` |
| Inspect the caller chain | `bt` | `bt` |
| Inspect the arguments | `frame variable` | `info args` |
| Finish the program | `continue` | `continue` |

Use `--debug-info` for the export and `-O2` for Clang to examine the optimized image. See the [native manual](../tools/native.md) for other host signatures and providers.

## Interpreting a trace

| What you see | What to check |
| --- | --- |
| A worker name with a numeric prefix | Internal symbols include a worker ID and readable procedure name. Named slots and parameters can appear as numbered fields, especially for composite inputs. The public C symbol retains its declared ABI. |
| A source line but unfamiliar columns or types | Vive emits the original file and line at checked instructions. Columns, types and compiler temporaries reflect generated C. Compiling saved lowered text as a new input points the line table at that text. |
| A missing breakpoint or local | Fusion and vectorization can combine several operations at one site. Eliminated code can lose its breakpoint. Explicit tail transfers can reuse a frame. Rebuild with `--debug` to step through the source. |
| A profiler shows fewer callers than the debugger | Physical frames depend on the unwinder. Recover inlined calls with a DWARF-aware symbolizer. Try `llvm-symbolizer --obj=PATH --inlining ADDRESS` with an address adjusted for load-time relocation. |
| `<vive-generated>` or a runtime header | Adapters and providers have their own source locations. Build the relevant dependency with symbols if you need its internals. An archived object carries the information its publisher included. |
| A breakpoint points to the wrong line after an edit | Check that the source tree and symbols match the loaded image. Map moved source directories in the debugger. The [cached rebuild fixture](../tests/integration/tooling/package_debug.py) inserts three lines and checks that the native breakpoint moves with the reader. |

To include the call chain in a UBSan report, set `UBSAN_OPTIONS=print_stacktrace=1` and put `llvm-symbolizer` on `PATH`. To select a particular symbolizer, append `:external_symbolizer_path=/absolute/path/to/llvm-symbolizer` to that value.
