# Use Vive from Python

Install a platform wheel of `vive-compiler` into Python 3.11 or newer.
The import is `vive`. The wheel contains one compiler executable, the
Core standard library and the native runtime. Checking and generating C need
no extra packages, source checkout, network access or Lean installation.
Building a native library also needs a C compiler and the target linker.

## Build a library

For a project with a `vive.toml` and an `[exports]` table, use the same
[package compiler](../core/design/packages.md) as the repository driver.

```python
import vive

report = vive.build("packets", "packets.so", header="packets.h", cc="clang")
print(report["objects"])  # Only the objects compiled on this build
```

Use `kind="static"` for a static library. Pass `cache=...` to choose the
package cache. A build reuses unchanged workers and keeps its compiler
processes alive across package operations. Python is off the native execution
path. The generated header defines the ABI, including the distinction between
successful and refused operations. The [installed-wheel test](smoke.py)
uses ctypes to borrow a writable Python buffer without copying it.

## Generate C for an existing build

```python
api = vive.export("index.vive", {"run": "vive_index"}, "generated")
print(api["exports"][0]["declaration"])
print(api["sources"])  # Files to track for incremental builds
```

The compiler writes C and an ABI header for each selected procedure. Exports
use ASCII C identifiers starting with `vive_`. Use `vive.runtime` for the
include path and any required runtime sources. See the
[native manual](../core/tools/native.md) for providers and link options.
The API raises `subprocess.CalledProcessError` with compiler diagnostics
in `stderr`. Use `vive.compiler` to invoke the executable directly.

```sh
python -m vive check index.vive
python -m vive export index.vive run vive_index > index.c
python -m vive package --help
```

The console command `vive` accepts the same arguments. The developer
checkout supplies proof inspection, the editor and research tooling.

## Stage sources for a C or C++ build

Run the generator before configuring the downstream build. Select procedures
from a single file or use the exports declared in a package.

```sh
python -m vive.stage index.vive generated/index run=vive_index --depfile index.d
python -m vive.stage packets generated/packets
```

The output directory contains the generated C, public headers
(`vive_index.abi.h` or `package.h`), runtime sources and headers,
`LICENSE`, `NOTICE` and `sources.cmake`. You can move this directory
to a machine without Vive, Python or Lean. Include the public header in
the caller and compile the generated units as C11. For example, in a
Linux CMake project with C and C++ enabled and an existing target `app`,

```cmake
include("${CMAKE_CURRENT_SOURCE_DIR}/generated/index/sources.cmake")
target_sources(app PRIVATE ${VIVE_SOURCES} ${VIVE_RUNTIME_SOURCES})
target_include_directories(app PRIVATE ${VIVE_INCLUDE_DIRS})
target_compile_features(app PRIVATE c_std_11)
find_package(Threads REQUIRED)
target_link_libraries(app PRIVATE Threads::Threads m)
```

Provide any foreign functions used by the program. When combining groups
from the same compiler, compile each required runtime file only once.
Use the fragment's list of current units even if an earlier run left
other files in the directory.

For package generation without copying runtime files, call
`vive.export_package("packets", "generated/packets")`. Its report lists
the generated C filenames in `units`, required runtime filenames in
`runtime` and transitive inputs in `sources`. A reachable worker
supplied only as a prebuilt object cannot be emitted as C.

Staging preserves timestamps for unchanged files. The optional Ninja depfile
targets `OUTPUT/sources.cmake` and tracks transitive sources, the compiler
and copied runtime files. Keep it on the generator machine. When running
staging from Ninja, declare the generated C and headers as additional outputs
and use `restat = 1`.

For a development build with the wheel installed, CMake 3.19 or newer
can regenerate a package when its inputs change. Replace the `include`
line above with the following. Select the wheel's environment with
`-DPython3_EXECUTABLE=/path/to/venv/bin/python`.
Use `-G Ninja` for rapid edits. Some Make versions miss changes to a
generated file in the same second as the previous compilation.

```cmake
find_package(Python3 REQUIRED COMPONENTS Interpreter)
execute_process(COMMAND "${Python3_EXECUTABLE}" -I -c "import vive; print(vive.cmake)"
                OUTPUT_VARIABLE module OUTPUT_STRIP_TRAILING_WHITESPACE
                COMMAND_ERROR_IS_FATAL ANY)
include("${module}")
vive_generate(packets generated/packets)
```

Input paths are relative to the source directory and output paths to the
build directory. For a file, use `vive_generate(index.vive generated/index run=vive_index)`.
CMake refreshes the source list before scheduling compilation, including
when a package edit adds or removes a worker. Compile with strict floating
point flags and keep C++ precompiled headers off the C units.

## Build and test the wheel

From a clean Git checkout with Core's pinned Lean release installed, run

```sh
python3 -m pip wheel --no-deps ./python -w /tmp/vive-wheels
python3 -m venv /tmp/vive-test
/tmp/vive-test/bin/pip install --no-index /tmp/vive-wheels/vive_compiler-*.whl
CC=clang /tmp/vive-test/bin/python -I python/smoke.py
```

Use `VIVE_BENCH_LAKE` to select the Lake executable. Each build targets
the host platform. Its version includes the Git commit, so consumers can
pin an exact build. No CPython extension is needed. Share the wheel via
an authorized artifact store and keep generated binaries out of Git.

For a private build of uncommitted changes, add `-Cdev=true` to
`pip wheel`. Each build gets a unique development version with the base
commit and skips compression for faster local iteration. Keep the edits
to reproduce it. Use a clean, committed revision for release builds.

The wheel build uses its own Lake cache in `core/.lake/wheel`. It links the
native and package commands into one executable. Lean's JSON modules need
runtime initialization, without the interactive Lean compiler. This
optimization affects the compiler executable only. Generated code uses
the package's normal profile and C toolchain. The distribution includes
the Vive and Lean license notices.

[Wheel CI](../.github/workflows/wheels.yml) builds Linux x86-64, Linux
ARM64 and macOS 15+ Apple Silicon on native runners. Each job installs
its wheel into a fresh virtual environment and tests it outside the
checkout before uploading the artifact. Select the platform for the
machine running the compiler. The three wheels share one Git version.
