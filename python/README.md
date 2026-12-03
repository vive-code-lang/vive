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
