# Debugging native Vive code

Use the project command to build an executable or library with source information.

```sh
./vive build ./app --debug
./vive build ./app --debug-info
./vive test ./app --sanitize address,undefined
```

- `--debug` selects the development profile. It keeps Vive workers out of line, disables optional optimization passes and compiles with `-g -O0`.
- `--debug-info` keeps the selected optimization level. Use it for profiling or to investigate an optimized build.
- `--sanitize` selects compiler instrumentation and includes debug information. Use a compiler and runtime that support the selected sanitizer. For address reports that require a symbolizer, put `llvm-symbolizer` on your path.

Debug builds keep frame pointers and disable optional sibling calls. On macOS, keep the matching `.dSYM` alongside the linked binary. On Linux, retain the unstripped binary or the corresponding separate debug file. For a static library, keep the debug information through the final link. Map source directories in your debugger if you move the sources to another machine.

## Step through an imported call

This fixture calls from [a frame module](../tests/integration/tooling/entry.vive) through [a Surface module](../tests/integration/tooling/middle.vive) into [an imported function](../tests/integration/tooling/arithmetic.vive).

```sh
cd core
lake build nativeC
python3 tests/integration/tooling/debug.py --run
```

The test builds with Clang at `-O0` and `-O2`, stops in LLDB or GDB at `arithmetic.vive:4`, prints `bt` and continues. The optimized trace includes the inlined `increment`, `calculate` and `compute` frames. Without `--run` the test resolves breakpoints from debug information and runs the binaries outside the debugger. It instruments intentional unsigned wrap separately to check the sanitizer's source location.

The fixtures use LLDB when available. Otherwise they use GDB and GNU `addr2line` to inspect the address and inline chain of each breakpoint.

For your own program, open the binary in LLDB or GDB and set a file and line breakpoint. In LLDB, use `breakpoint set --file arithmetic.vive --line 4`, `run`, `bt` and `frame variable`. A profiling tool that reads DWARF can resolve inlined workers from the same binary.

To symbolize an address manually, run `llvm-symbolizer --obj=PATH --inlining ADDRESS`. Supply the address in the linked image after accounting for any relocation at load time. To see the call chain in a UBSan report, set `UBSAN_OPTIONS=print_stacktrace=1`. If the runtime cannot find `llvm-symbolizer`, append `:external_symbolizer_path=/absolute/path/to/llvm-symbolizer` to that value.

## Compile generated C directly

Pass `--debug` or `--debug-info` to `nativeC` after the source and export arguments. These options control C generation. Supply debug and optimization flags to the C compiler too.

```sh
.lake/build/bin/nativeC export tests/integration/tooling/entry.vive compute vive_calc --debug > /tmp/calc.c
clang -I runtime -g -O0 -fno-omit-frame-pointer -fno-optimize-sibling-calls -c /tmp/calc.c -o /tmp/calc.o
```

Vive emits C line directives at the checked instruction sites. Internal symbols include a unique worker number and readable source name. Frame slots and Surface parameter carriers include their source names where available. A composite parameter can appear as several numbered carriers. The public C symbols and calling convention stay the same.

## Interpreting a trace

- Use the Vive file and line. Columns and displayed variable types come from the generated C. Some local values are compiler temporaries.
- A fused or vectorized operation can stand for several statements. It uses the selected operation or loop site. Code eliminated by either compiler may have no breakpoint or local value. Explicit tail transfers can reuse the caller's frame.
- Optimized debug builds preserve procedure boundaries through Vive package planning so the C compiler can record inline sites. The frames available to a profiler depend on its unwinder and inline-symbolization support. A raw address list alone cannot show inlining.
- Synthetic adapters can appear under `<vive-generated>`. Runtime headers and foreign providers have their own source locations. Build those dependencies with debug information if you need their internals. A precompiled dependency has only the source information included by its publisher.
- Emit from the original `.vive` source or a source package. If you materialize lowered Core text and compile it as a new source file, line tables refer to that text.
