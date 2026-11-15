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

## Loading operation elaborators only when selected

The Surface CLI loads three optional operation elaborators only after a source module selects them. A scalar diamond API imported 36 Surface modules, down from 42. The same API, emitted Core and refusal diagnostics matched byte for byte in 120 complete commands per host.

Median fresh-process wall time in milliseconds, twelve interleaved pairs per command:

| Public command | M5 parent | M5 candidate | Xeon parent | Xeon candidate |
| --- | ---: | ---: | ---: | ---: |
| Five-module diamond API | 70.66 | 66.37 | 122.23 | 118.05 |
| Storage uvarint reader, Core export | 71.02 | 65.11 | 123.77 | 119.14 |
| Plain multi-entry module API | 67.60 | 63.71 | 112.56 | 103.61 |
| Byte indexing, Core export | 69.77 | 63.96 | 113.61 | 110.48 |
| Missing module, expected refusal | 56.11 | 54.95 | 91.58 | 90.44 |

On the four successful commands, the M5 used 3.78–5.01 ms less median process CPU and the Xeon used 3.10–8.95 ms less. The missing import reached the checker before operation selection, and its paired timings varied in direction. The experiment measured fresh compiler commands on shared hosts. It provides no generated-program runtime measurement.

A fresh download matched the submitted archive. All 30 inventory members restored, and the saved reader reproduced all 240 command receipts with exit 0.

The parent was `4274c3527` and the candidate was `f8b6cb60e`. Python 3.12.13 ran on M5 Max and Python 3.12.3 on Xeon Platinum 8573C. All 54 operation component tests passed on Linux in ordinary and optimized Python. Their initial run was missing the retained lexical-plan fixture and exited 1; that run remains available. Each pair's exact command status, CPU and wall clocks, both output streams, the profiler and the result reader are in the [private release](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-operation-imports-20261115.tar.gz).

```sh
python3 scripts/artifacts.py --from release restore surface-operation-imports
packet=.research-cache/evidence/pattern-in-scope/surface-operation-imports-20261115
python3 -O "$packet/saved.py" "$packet"
```
