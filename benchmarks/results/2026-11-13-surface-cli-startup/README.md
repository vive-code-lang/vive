# Where Surface export time goes

A clean virtual environment cut a complete DefraDB reader export from
171.50 to 48.71 ms on the M5. Both ran Python 3.12.13 from the same base
installation and produced byte-identical Core. Starting Python with an empty
command took 132.13 ms in the active development environment and 16.67 ms in
the clean one. Python’s site initialization dominated the difference on this
machine.

| Fresh process, median ms | Active venv | Clean venv | Diagnostic without site startup |
|---|---:|---:|---:|
| Python startup | 132.13 | 16.67 | 14.71 |
| Scalar key width export | 171.45 | 49.28 | 47.94 |
| Readonly key reader export | 171.50 | 48.71 | 45.36 |
| Two-module mutable field export | 178.10 | 48.31 | 46.60 |

Twelve counterordered blocks ran the three complete `surface/vive
emit-core-export` commands and a Python startup control in all three
environments. Each corresponding Core product matched. The earlier full-process
clocks remain measurements of their original developer environment.

After importing the compiler, each round reparsed and rechecked the source
and its dependencies. Thirty interleaved rounds gave the following medians.

| Warm process, ms | Load and check | Emit Core text | Whole public CLI in process |
|---|---:|---:|---:|
| Scalar key width | 1.162 | 0.059 | 1.350 |
| Readonly key reader | 0.918 | 0.111 | 1.136 |
| Two-module mutable field | 1.592 | 0.166 | 1.833 |

The third column of timings runs the normal public CLI with fresh arguments.
It includes its own separate load and emit. An initial diagnostic call supplied
an explicit export root, changing a private helper’s visibility; using the CLI
default restored exact product equality. No compiler code changed.

For an isolated one-shot compiler timing on macOS or Linux:

```sh
python3 -m venv --without-pip /tmp/vive-compiler-venv
/tmp/vive-compiler-venv/bin/python surface/vive emit-core-export \
  surface/tests/algorithms/storage-uvarint/source.vive --entry read
```

Record the Python environment alongside fresh-command measurements. Retain
separate clocks for an already-running compiler, checked Core to C, Clang, and
execution of the built program. These measurements end at Surface’s Core text
output. The [raw clocks, matching outputs and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-cli-startup-20261113.tar.gz)
include the replay script and exact inputs.

```sh
python3 scripts/artifacts.py restore surface-cli-startup --from release
packet=.research-cache/evidence/pattern-in-scope/surface-cli-startup-20261113
python3 -O "$packet/saved.py" "$packet"
```
